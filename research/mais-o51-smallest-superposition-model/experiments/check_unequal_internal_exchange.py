"""Independent exact local global-exchange certificate on a rational ray.

Seven equations select two stationary shapes and their common penalty.
Rational contraction proves existence; global covers prove optimality.
This does not classify the entire ray away from the selected penalty.
"""
import argparse,json,sys,hashlib,platform
from pathlib import Path
from functools import lru_cache
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit,pieces
from check_unequal_parameter_rectangle import systems as generic,importance,ell
from check_symmetric_threshold_band import cover
from integer_bernstein_cover import coefficients
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g);AXES=(*VARS,ell)

def poly(p):
    return sp.Poly(p,*AXES)

def bound(p):
    """Absolute polynomial bound on |all coordinates|<=2."""
    return sum((abs(c)*2**sum(e) for e,c in p.terms()),Q(0))

def interval(p,center,radius):
    mid=p.eval(dict(zip(p.gens,center)))
    error=radius*sum(bound(p.diff(x)) for x in p.gens)
    return mid-error,mid+error

def contraction(equations,center,radius):
    variables=equations[0].gens;n=len(variables)
    at=dict(zip(variables,center))
    assert all(abs(c)+radius<2 for c in center)
    J=sp.Matrix([[p.diff(x).eval(at) for x in variables] for p in equations])
    W=J.inv()
    residual=W*sp.Matrix([p.eval(at) for p in equations])
    second=[sum(bound(p.diff(x).diff(y)) for x in variables for y in variables) for p in equations]
    ratios=[]
    for i in range(n):
        lipschitz=radius*sum(abs(W[i,k])*second[k] for k in range(n))
        ratio=abs(residual[i])/radius+lipschitz
        if ratio>=1:
            raise ValueError(f'Contraction self-map fails in row {i}')
        ratios.append(ratio)
    return max(ratios)

def inputs(record):
    if 'proof_inputs' in record:
        return record['proof_inputs']
    vals=[*record['common'],*record['mixed'],record['penalty']]
    center=[sp.floor(Q(x)*10**50)/10**50 for x in vals]
    common=center[:3];mixed=center[3:6]
    swap=[1/common[0],1-common[0]+common[0]*common[2],1-common[0]+common[0]*common[1]]
    boxes={}
    for label,pt,radii in [('common',common,('.000001','.000001','.000001')),
                           ('swapped-common',swap,('.000001','.000001','.000001')),
                           ('mixed',mixed,('.00001','.000001','.00001')),
                           ('swapped-mixed',mixed,('.001','.001','.01'))]:
        # Swapped mixed continuation remains near its I=1 shape. The
        # orientation sign test removes it, so a loose box suffices.
        boxes[label]=[[str(c-Q(r)),str(c+Q(r))] for c,r in zip(pt,radii)]
    return {'S':record['S'],'I':record['I'],'center':list(map(str,center)),
            'radius':str(Q(1,10**40)),'boxes':boxes,
            'penalty_band':[str(center[6]-Q(1,10**10)),str(center[6]+Q(1,10**10))]}

def verify(data):
    S,I=Q(data['S']),Q(data['I']);radius=Q(data['radius'])
    center=list(map(Q,data['center']));band=tuple(map(Q,data['penalty_band']))
    boxes={k:[tuple(map(Q,p)) for p in val] for k,val in data['boxes'].items()}
    assert 0<S<1 and Q(99,100)<I<1 and 0<band[0]<center[6]-radius<center[6]+radius<band[1]
    rows={key:tuple(poly(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in generic().items()}
    xs=sp.symbols('x0:6');jointvars=(*xs,ell)
    joint=[];jrows=[]
    for offset,code in ((0,'++-+'),(3,'++--')):
        K,T,B=rows[0,code]
        sub=dict(zip(VARS,xs[offset:offset+3]))
        kk,tt,bb=[p.as_expr().subs(sub) for p in (K,T,B)]
        jrows.append(tuple(sp.Poly(p,*jointvars) for p in (kk,tt,bb)))
        joint.extend(sp.Poly(2*bb.diff(x)*tt-bb*tt.diff(x),*jointvars) for x in xs[offset:offset+3])
    K,T,B=jrows[0];Ka,Ta,Ba=jrows[1]
    joint.append((K-Ka)*T*Ta-B*B*Ta+Ba*Ba*T)
    with stage('exchange-root-contraction'):
        ratio=contraction(joint,center,radius)
        bad=center.copy();bad[6]+=Q(1,10**6)
        try:
            contraction(joint,bad,radius)
        except ValueError:
            pass
        else:
            raise AssertionError('Accepted a displaced false tie root')
        print('Joint root exists uniquely; false displaced tie rejected',flush=True)
    axis=I*v.subs(s,S)
    for offset,(K,T,B) in zip((0,3),jrows):
        assert interval(T,center,radius)[0]>0 and interval(B,center,radius)[0]>0
        assert interval((K-axis)*T-B*B,center,radius)[1]<0
        assert all(0<center[j]-radius<center[j]+radius<1 for j in range(offset,offset+3))
    # Strict interference ordering at the selected tie, with positive T.
    K,T,B=jrows[0];Ka,Ta,Ba=jrows[1]
    order=sp.Poly(xs[0],*jointvars)*B*Ta-sp.Poly(xs[3],*jointvars)*Ba*T
    assert interval(order,center,radius)[0]>0
    for name,offset in (('common',0),('mixed',3)):
        assert all(lo<center[offset+j]-radius<center[offset+j]+radius<hi for j,(lo,hi) in enumerate(boxes[name]))
    # Uniform small-ratio exclusion. Every competitive squared signal <25.
    vv=v.subs(s,S);qq=1-S;lo=band[0]
    assert 3*vv/qq<Q(24,26)**2
    assert I*vv*Q(1,20)**2>2*vv*Q(95,100)*Q(1,100)**2
    assert I*qq/243>2*vv*Q(1,400)
    assert qq*(1-Q(28,1000))**3/3>vv
    assert vv+2*lo-2*vv/Q(95,100)>0
    # These imply .95<rho<1.25, t<.0125 for d<.01; a non-affine
    # weak output predicts <=c+2t<.028 and already loses to the axes.
    # A centered affine weak output has excess >=t^2*(n*v+2lo-2n*v/.95)>0.
    print('Small-ratio exclusion passed',flush=True)
    point=dict(zip(VARS,center[:3]));K0,T0,B0=rows[0,'++-+']
    Tw,Bw=[poly(p.as_expr().subs(point)) for p in (T0,B0)]
    counts=[]
    local={ (0,'++-+'):'common',(1,'++-+'):'swapped-common',
            (0,'++--'):'mixed',(1,'++--'):'swapped-mixed'}
    for key,(K,T,B) in rows.items():
        with stage('exchange-global-exclusion',orientation=key[0],chamber=key[1]):
            print('Global exclusion',key,flush=True)
            eq=[2*B.diff(x)*T-B*T.diff(x) for x in VARS]
            tests=[(K-K0)*T*Tw+Bw*Bw*T-B*B*Tw]
            if key in local:
                box=boxes[local[key]]
                pt={x:(a+b)/2 for x,(a,b) in zip(VARS,box)};pt[ell]=sum(band)/2
                J=sp.Matrix([[p.diff(x).eval(pt) for x in VARS] for p in eq])
                W=J.inv()
                eq=[sum((eq[j]*W[i,j] for j in range(3)),poly(0)) for i in range(3)]
            tests += [sign*p for p in eq for sign in (-1,1)]
            region=[(Q(1,100),Q(1)),unit,unit,band]
            if key in local and all(max(a,lo)<min(b,hi) for (a,b),(lo,hi) in zip(region,boxes[local[key]])):
                for j,(left,right) in enumerate(boxes[local[key]]):
                    a,b=region[j];left=max(a,left);right=min(b,right)
                    assert left<right
                    for part in ((a,left),(right,b)):
                        if part[0]<part[1]:
                            dom=region.copy();dom[j]=part
                            counts.append(cover(tests,dom))
                    region[j]=(left,right)
            else:
                counts.append(cover(tests,region))
    # Restore only three possible root neighborhoods by strict curvature.
    for key in ((0,'++-+'),(1,'++-+'),(0,'++--')):
        with stage('exchange-local-curvature',orientation=key[0],chamber=key[1]):
            _,T,B=rows[key];box=boxes[local[key]]
            mat=[[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x).diff(y))*T*T
                  +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
                  +B*B*T.diff(x).diff(y)*T-2*B*B*T.diff(x)*T.diff(y)
                  for y in VARS] for x in VARS]
            at={x:(a+b)/2 for x,(a,b) in zip(VARS,box)};at[ell]=sum(band)/2
            M=sp.Matrix([[p.eval(at) for p in row] for row in mat])
            L,_=M.LDLdecomposition(hermitian=False);W=L.inv()
            bounds={}
            for i in range(3):
                for j in range(i,3):
                    p=sum((mat[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),poly(0))
                    arr,scale=coefficients(p,box+[band],with_scale=True)
                    bounds[i,j]=Q(int(arr.min() if i==j else abs(arr).max()),scale)
            assert all(bounds[i,i]>0 for i in range(3))
            assert all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(3) for j in range(i+1,3))
            print('Strict curvature',key,flush=True)
    # The orientation-1 common stationary root is the same physical
    # configuration represented with d'=1/d>1, hence outside ordered domain.
    transform={d:1/d,f:1-d+d*g,g:1-d+d*f}
    _,T1,B1=rows[1,'++-+']
    assert sp.cancel(T1.as_expr().subs(transform,simultaneous=True)-T0.as_expr()/d**4)==0
    assert sp.cancel(B1.as_expr().subs(transform,simultaneous=True)-B0.as_expr()/d**2)==0
    dc,fc,gc=center[:3]
    images=[(1/(dc+radius),1/(dc-radius)),
            (1-(dc+radius)+(dc-radius)*(gc-radius),1-(dc-radius)+(dc+radius)*(gc+radius)),
            (1-(dc+radius)+(dc-radius)*(fc-radius),1-(dc-radius)+(dc+radius)*(fc+radius))]
    assert images[0][0]>1
    assert all(a<lo<hi<b for (a,b),(lo,hi) in zip(boxes['swapped-common'],images))
    # The other mixed orientation cannot win: swapping assigns the lower
    # reconstruction loss to feature 1 and strictly lowers the objective.
    A,Bs=next((A,B) for code,A,B in pieces(-1,1,f) if code=='++-+')
    C,Bw0=next((A,B) for code,A,B in pieces(-1,d*d,g) if code=='++--')
    _,T,B=rows[1,'++--']
    orientation=B*B*poly((C-A).subs(s,S))-2*B*T*poly((Bw0-Bs).subs(s,S))
    cover([orientation],boxes['swapped-mixed']+[band])
    print('All competing orientations excluded',flush=True)
    # Negative global control: falsely claim axes win near the root.
    false=poly((rows[0,'++-+'][0]-axis)*rows[0,'++-+'][1]-rows[0,'++-+'][2]**2)
    tiny=[(c-radius,c+radius) for c in [*center[:3],center[6]]]
    try:
        cover([false],tiny)
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted false axis optimum')
    return {'status':'verified','scope':'one unequal internal global exchange and a local penalty neighborhood; not a full ray',
            'proof_inputs':data,'root_contraction_ratio':str(ratio),'exclusion_leaves':sum(counts),
            'equations':[str(p.as_expr()) for p in joint],
            'configurations_below_at_above_locally':[2,4,2],
            'strong_feature_both_branches':1,'chambers':[['++-+','++-+'],['++-+','++--']],
            'false_displaced_tie_rejected':True,'false_axis_optimum_rejected':True}

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,required=True);p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():
        p.error('Use a fresh report path')
    with stage('unequal-internal-exchange'):
        result=verify(inputs(json.loads(args.input.read_text(encoding='utf-8'))))
        from importlib.metadata import version
        files=[Path(__file__),Path(__file__).with_name('check_unequal_parameter_rectangle.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_symmetric_threshold_band.py'),
               Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),versions={x:version(x) for x in ('sympy','numpy')},
                      source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Verified unequal internal global exchange:',args.report,flush=True)
