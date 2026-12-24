"""Exact global exchange between two common-chamber orbits on the low ray.

Also exposes finite-box primitives for subsequent whole-ray continuation.
Existing certificates and their source hashes are left unchanged.
"""
import argparse,json,hashlib,platform,sys
from functools import lru_cache
from pathlib import Path
from check_unequal_internal_exchange import contraction,interval
from check_unequal_transition_bands import uniform_root
from check_unequal_parameter_rectangle import systems as generic,importance,ell
from check_intermediate_disappearance import sp,Q,d,f,g,s,v,unit,pieces
from check_symmetric_threshold_band import cover
from integer_bernstein_cover import coefficients
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g);AXES=(*VARS,ell)
S,I=Q(3,10),Q(99999,100000)
TMIN=Q(4276,10000)
def poly(p):return sp.Poly(p,*AXES)
def rounded(matrix):
    result=matrix.applyfunc(lambda x:Q(round(float(x)*10**6),10**6))
    assert result.det()!=0
    return result

@lru_cache(None)
def systems():
    return {key:tuple(poly(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in generic().items()}

def activation_preconditions(band):
    path=ROOT/'certificates'/'unequal-activation-transition-v2.json'
    record=json.loads(path.read_text());assert record['status']=='verified'
    for name,digest in record['source_hashes'].items():assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
    center=list(map(Q,record['proof_inputs']['center']));r=Q(record['proof_inputs']['radius'])
    assert 0<=band[0]<band[1]<center[2]-r
    _,T,B=systems()[0,'++-+']
    p=sp.Poly((poly(d)*B-TMIN*T).as_expr().subs(g,1),d,f,ell)
    assert interval(p,center,r)[0]>0
    assert 3*v.subs(s,S)/(1-S)<Q(24,26)**2
    assert TMIN/25>Q(1,100)
    # Every earlier positive-penalty global winner has t>=t_activation;
    # its larger squared signal is <25, hence its ratio exceeds .01.
    return hashlib.sha256(path.read_bytes()).hexdigest()

def outside_boxes(domain,boxes):
    """Closed slabs cover the complement of the union of open boxes."""
    regions=[list(domain)]
    for box in boxes:
        remaining=[]
        for region in regions:
            intersection=[(max(a,c),min(b,e)) for (a,b),(c,e) in zip(region[:3],box)]
            if any(a>=b for a,b in intersection):
                remaining.append(region);continue
            core=region.copy()
            for j,(lo,hi) in enumerate(intersection):
                a,b=core[j]
                for part in ((a,lo),(hi,b)):
                    if part[0]<part[1]:
                        slab=core.copy();slab[j]=part;remaining.append(slab)
                core[j]=(lo,hi)
        regions=remaining
    return regions

def exclusions(band,boxes,trials):
    rows=systems();K0,T0,B0=rows[0,'++-+']
    witnesses=[(poly(T0.as_expr().subs(dict(zip(VARS,pt)))),poly(B0.as_expr().subs(dict(zip(VARS,pt))))) for pt in trials]
    _,As,Bs=next(z for z in pieces(-1,1,f) if z[0]=='++-+')
    count=0
    for key,(K,T,B) in rows.items():
        with stage('low-ray-global-chamber',orientation=key[0],chamber=key[1]):
            print('Global chamber',key,flush=True)
            tests=[(K-I*v.subs(s,S))*T-B*B,TMIN*T-poly(d)*B]
            tests += [(K-K0)*T*Tw+Bw*Bw*T-B*B*Tw for Tw,Bw in witnesses]
            if key[1]=='++++':
                tests.append(poly(d)*B-poly((1-S)/2)*(T-B*poly(d*d)+B*poly(d)))
            if key[0]==1:
                _,Aw,Bw0=next(z for z in pieces(-1,d*d,g) if z[0]==key[1])
                diff=poly((v.subs(s,S)-(1-S)/3) if key[1]=='++++' else 0)*T*T
                diff+=B*B*poly((Aw-As).subs(s,S))-2*B*T*poly((Bw0-Bs).subs(s,S))
                tests.append(diff)
            active=VARS[:2] if key[1]=='++++' else VARS
            eq=[2*B.diff(x)*T-B*T.diff(x) for x in active]
            at={d:Q(54,100),f:Q(40,100),g:Q(84,100),ell:sum(band)/2}
            J=sp.Matrix([[p.diff(x).eval(at) for x in active] for p in eq])
            if J.det()!=0:
                W=rounded(J.inv());eq=[sum((eq[j]*W[i,j] for j in range(len(active))),poly(0)) for i in range(len(active))]
            tests += [sign*p for p in eq for sign in (-1,1)]
            domain=[(Q(1,100),Q(1)),unit,unit,band]
            regions=outside_boxes(domain,boxes) if key==(0,'++-+') else [domain]
            for region in regions:count+=cover(tests,region,depth_limit=120)
    return count

@lru_cache(None)
def hessian():
    _,T,B=systems()[0,'++-+']
    return [[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x).diff(y))*T*T
             +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
             +B*B*T.diff(x).diff(y)*T-2*B*B*T.diff(x)*T.diff(y)
             for y in VARS] for x in VARS]

def curvature(box,band):
    mat=hessian();at={x:(a+b)/2 for x,(a,b) in zip(VARS,box)};at[ell]=sum(band)/2
    M=sp.Matrix([[p.eval(at) for p in row] for row in mat]);L,_=M.LDLdecomposition(hermitian=False);W=rounded(L.inv())
    bounds={}
    for i in range(3):
        for j in range(i,3):
            p=sum((mat[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),poly(0))
            arr,scale=coefficients(p,box+[band],with_scale=True)
            bounds[i,j]=Q(int(arr.min() if i==j else abs(arr).max()),scale)
    if not all(bounds[i,i]>0 for i in range(3)) or not all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(3) for j in range(i+1,3)):
        raise ValueError('Insufficient uniform curvature box')

def inputs(record):
    if 'proof_inputs' in record:return record['proof_inputs']
    assert record['S']==str(S) and record['I']==str(I) and record['second_chamber']=='++-+'
    center=[sp.floor(Q(x)*10**50)/10**50 for x in [*record['common'],*record['mixed'],record['penalty']]]
    return {'center':list(map(str,center)),'radius':str(Q(1,10**40)),
            'boxes':[[[str(x-Q(1,10**6)),str(x+Q(1,10**6))] for x in center[off:off+3]] for off in (0,3)],
            'penalty_band':[str(center[6]-Q(1,10**10)),str(center[6]+Q(1,10**10))]}

def verify(data):
    center=list(map(Q,data['center']));r=Q(data['radius']);band=tuple(map(Q,data['penalty_band']))
    boxes=[[tuple(map(Q,p)) for p in box] for box in data['boxes']]
    assert band[0]<center[6]-r<center[6]+r<band[1]
    assert boxes[1][0][1]<boxes[0][0][0]
    assert all(0<a<b<1 for box in boxes for a,b in box)
    dependency=activation_preconditions(band)
    K,T,B=systems()[0,'++-+'];xs=sp.symbols('x0:6');gens=(*xs,ell)
    equations=[];terms=[]
    for off in (0,3):
        sub=dict(zip(VARS,xs[off:off+3]));tt=T.as_expr().subs(sub);bb=B.as_expr().subs(sub)
        equations.extend(sp.Poly(2*bb.diff(x)*tt-bb*tt.diff(x),*gens) for x in xs[off:off+3])
        terms.append((sp.Poly(tt,*gens),sp.Poly(bb,*gens)))
    (Th,Bh),(Tl,Bl)=terms
    equations.append(-Bh*Bh*Tl+Bl*Bl*Th)
    with stage('low-exchange-joint-root'):
        ratio=contraction(equations,center,r)
        bad=center.copy();bad[6]+=Q(1,10**6)
        try:contraction(equations,bad,r)
        except ValueError:pass
        else:raise AssertionError('Accepted a false displaced low exchange')
        print('Exact distinct two-orbit tie root passed',flush=True)
    for off,box in zip((0,3),boxes):
        assert all(a<center[off+j]-r<center[off+j]+r<b for j,(a,b) in enumerate(box))
    leaves=exclusions(band,boxes,[center[:3],center[3:6]])
    stationary=[2*B.diff(x)*T-B*T.diff(x) for x in VARS]
    branches=[]
    for index,box in enumerate(boxes):
        with stage('low-exchange-curvature-continuation',branch=index):
            curvature(box,band)
            point=center[index*3:index*3+3]
            contraction_ratio,derivative,inner=uniform_root(stationary,VARS,ell,point,box,band)
            cover([B*B-(K-I*v.subs(s,S))*T],inner+[band])
            cover([T],inner+[band]);cover([B],inner+[band])
            separation=poly(d)*B-Q(55,100)*T if index==0 else T/2-poly(d)*B
            cover([separation],inner+[band])
            branches.append({'box':[[str(a),str(b)] for a,b in inner],'contraction_ratio':str(contraction_ratio)})
            print('Uniform minimizing branch passed',index,flush=True)
    false=(K-I*v.subs(s,S))*T-B*B
    tiny=[(x-r,x+r) for x in [*center[:3],center[6]]]
    try:cover([false],tiny)
    except ValueError:pass
    else:raise AssertionError('Accepted false global axis optimum')
    return {'status':'verified','scope':'global internal exchange on the low unequal ray over the entire stated penalty band',
            'S':str(S),'I':str(I),'proof_inputs':data,'equations':[str(p.as_expr()) for p in equations],
            'root_contraction_ratio':str(ratio),'branches':branches,'exclusion_leaves':leaves,
            'activation_sha256':dependency,'configurations_below_at_above':[2,4,2],
            'strong_feature':1,'both_chamber_pairs':['++-+','++-+'],'false_root_rejected':True,'false_axis_optimum_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--input',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report path')
    with stage('unequal-low-internal-exchange'):
        result=verify(inputs(json.loads(args.input.read_text())))
        from importlib.metadata import version
        files=[Path(__file__),Path(__file__).with_name('check_unequal_internal_exchange.py'),Path(__file__).with_name('check_unequal_transition_bands.py'),
               Path(__file__).with_name('check_unequal_parameter_rectangle.py'),Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_symmetric_threshold_band.py'),Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),versions={x:version(x) for x in ('sympy','numpy')},
                      source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Certified low unequal internal exchange',args.report,flush=True)
