"""Exact local global activation transition on an explicit unequal ray.

The entire ray away from this neighborhood is not certified by this file.
"""
import argparse,json,sys,hashlib,platform
from pathlib import Path
from check_unequal_internal_exchange import contraction,interval
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit
from check_unequal_parameter_rectangle import systems as generic,importance,ell
from check_symmetric_threshold_band import cover
from integer_bernstein_cover import coefficients
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g);AXES=(*VARS,ell)
def poly(x):
    return sp.Poly(x,*AXES)

def make_inputs(record):
    if 'proof_inputs' in record:
        return record['proof_inputs']
    center=[sp.floor(Q(x)*10**50)/10**50 for x in [*record['common'][:2],record['penalty']]]
    return {'S':record['S'],'I':record['I'],'center':list(map(str,center)),
            'radius':str(Q(1,10**40)),
            'box':[[str(c-Q(1,10000)),str(c+Q(1,10000))] for c in center[:2]]+[['9999/10000','10001/10000']],
            'penalty_band':[str(center[2]-Q(1,10**10)),str(center[2]+Q(1,10**10))]}

def verify(data):
    S,I=Q(data['S']),Q(data['I']);center=list(map(Q,data['center']));radius=Q(data['radius'])
    band=tuple(map(Q,data['penalty_band']));box=[tuple(map(Q,p)) for p in data['box']]
    assert 0<S<1 and 0<I<1 and 0<band[0]<center[2]-radius<center[2]+radius<band[1]
    assert all(lo<center[j]-radius<center[j]+radius<hi for j,(lo,hi) in enumerate(box[:2]))
    assert box[2][0]<1<box[2][1]
    rows={key:tuple(poly(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in generic().items()}
    K0,T0,B0=rows[0,'++-+']
    eq=[2*B0.diff(x)*T0-B0*T0.diff(x) for x in VARS]
    reduced=[sp.Poly(p.as_expr().subs(g,1),d,f,ell) for p in eq]
    with stage('activation-root-contraction'):
        ratio=contraction(reduced,center,radius)
        bad=center.copy();bad[2]+=Q(1,10**6)
        try:
            contraction(reduced,bad,radius)
        except ValueError:
            pass
        else:
            raise AssertionError('Accepted displaced false interface root')
        print('Exact interface root exists; false displaced root rejected',flush=True)
    small=lambda p:sp.Poly(p.as_expr().subs(g,1),d,f,ell)
    axis=I*v.subs(s,S)
    for p in (T0,B0):
        assert interval(small(p),center,radius)[0]>0
    assert interval(small((K0-axis)*T0-B0*B0),center,radius)[1]<0
    assert 0<center[0]-radius<center[0]+radius<1 and 0<center[1]-radius<center[1]+radius<1
    # Bias stationarity is exactly the centered-affine interface condition.
    W=poly((1-S)/2)*(T0-B0*poly(d*d)+B0*poly(d))-B0*poly(d)
    assert small(eq[2]-2*I*poly(d*d)*W).is_zero
    print('Affine bias seam identity passed',flush=True)
    # Exact crossing direction from the implicit stationary equations.
    J=sp.Matrix([[p.diff(x).as_expr() for x in VARS] for p in eq])
    Jthird=J.copy();Jthird[:,2]=sp.Matrix([-p.diff(ell).as_expr() for p in eq])
    determinant=small(poly(J.det(method='domain-ge')))
    numerator=small(poly(Jthird.det(method='domain-ge')))
    assert interval(determinant*numerator,center,radius)[0]>0
    print('Weak activation crosses transversely as penalty increases',flush=True)
    point={d:center[0],f:center[1],g:Q(1)}
    Tw,Bw=[poly(p.as_expr().subs(point)) for p in (T0,B0)]
    vv=v.subs(s,S);qq=1-S
    assert 3*vv/qq<Q(24,26)**2
    # For d<.01, c<.0025. J>=I*v-2*v*c, whereas this fixed
    # feasible trial beats that lower bound over the entire penalty band.
    cover([(poly(axis-2*vv*Q(1,400))-K0)*Tw+Bw*Bw],[unit]*3+[band])
    print('Small-ratio exclusion passed',flush=True)
    counts=[]
    for key,(K,T,B) in rows.items():
        with stage('activation-global-exclusion',orientation=key[0],chamber=key[1]):
            print('Global exclusion',key,flush=True)
            eqs=[2*B.diff(x)*T-B*T.diff(x) for x in VARS]
            tests=[(K-K0)*T*Tw+Bw*Bw*T-B*B*Tw]
            retained=key in ((0,'++-+'),(0,'++++'))
            if retained:
                active=VARS if key[1]=='++-+' else VARS[:2]
                eqs=eqs[:len(active)]
                at={**point,ell:center[2]}
                W0=sp.Matrix([[p.diff(x).eval(at) for x in active] for p in eqs]).inv()
                eqs=[sum((eqs[j]*W0[i,j] for j in range(len(active))),poly(0)) for i in range(len(active))]
            tests += [sign*p for p in eqs for sign in (-1,1)]
            region=[(Q(1,100),Q(1)),unit,unit,band]
            if retained:
                target=box if key[1]=='++-+' else box[:2]
                for j,(lo,hi) in enumerate(target):
                    left,right=region[j];lo=max(left,lo);hi=min(right,hi)
                    for part in ((left,lo),(hi,right)):
                        if part[0]<part[1]:
                            dom=region.copy();dom[j]=part
                            counts.append(cover(tests,dom))
                    region[j]=(lo,hi)
            else:
                counts.append(cover(tests,region))
    for code,active,domain in [('++-+',VARS,box+[band]),('++++',VARS[:2],box[:2]+[unit,band])]:
        with stage('activation-local-curvature',chamber=code):
            _,T,B=rows[0,code];n=len(active)
            mat=[[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x).diff(y))*T*T
                  +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
                  +B*B*T.diff(x).diff(y)*T-2*B*B*T.diff(x)*T.diff(y)
                  for y in active] for x in active]
            at={**point,ell:center[2]}
            M=sp.Matrix([[p.eval(at) for p in row] for row in mat]);L,_=M.LDLdecomposition(hermitian=False);W0=L.inv()
            bounds={}
            for i in range(n):
                for j in range(i,n):
                    p=sum((mat[k][l]*(W0[i,k]*W0[j,l]) for k in range(n) for l in range(n)),poly(0))
                    arr,scale=coefficients(p,domain,with_scale=True)
                    bounds[i,j]=Q(int(arr.min() if i==j else abs(arr).max()),scale)
            assert all(bounds[i,i]>0 for i in range(n))
            assert all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(n) for j in range(i+1,n))
            print('Strict curvature',code,flush=True)
    # Negative global claim control at the feasible interface trial.
    false=(K0-axis)*T0-B0*B0
    tiny=[(c-radius,c+radius) for c in (center[0],center[1],Q(1),center[2])]
    try:
        cover([false],tiny)
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted false axis optimality')
    return {'status':'verified','scope':'one unequal global activation transition and local penalty neighborhood; not a full ray',
            'proof_inputs':data,'equations':[str(p.as_expr()) for p in reduced],
            'root_contraction_ratio':str(ratio),'exclusion_leaves':sum(counts),
            'strong_feature':1,'configurations_below_at_above_locally':[2,2,2],
            'weak_chambers_below_at_above':['++-+','++++','++++'],
            'false_displaced_root_rejected':True,'false_axis_optimum_rejected':True}

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,required=True);p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():
        p.error('Use a fresh report path')
    with stage('unequal-activation-transition'):
        result=verify(make_inputs(json.loads(args.input.read_text(encoding='utf-8'))))
        from importlib.metadata import version
        files=[Path(__file__),Path(__file__).with_name('check_unequal_internal_exchange.py'),
               Path(__file__).with_name('check_unequal_parameter_rectangle.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_symmetric_threshold_band.py'),
               Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),versions={x:version(x) for x in ('sympy','numpy')},
                      source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Verified unequal global activation transition:',args.report,flush=True)
