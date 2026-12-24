"""Continuous disappearance on the explicit unequal activation example ray."""
import argparse,json,hashlib,platform,sys
from pathlib import Path
import check_unequal_affine_continuation as family
from check_unequal_internal_exchange import contraction,interval
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit
from check_symmetric_threshold_band import cover
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g);AXES=(*VARS,ell)
def poly(x):return sp.Poly(x,*AXES)

def verify(data=None):
    source=ROOT/'certificates'/'unequal-affine-continuation-v1.json'
    record=json.loads(source.read_text());assert record['status']=='verified'
    for name,digest in record['source_hashes'].items():assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
    S,I=family.S,family.I
    E0=family.E.subs({s:S,d:0});N0=family.N.subs({s:S,d:0});V0=family.V.subs({s:S,d:0})
    eq=[sp.Poly(E0,f,ell),sp.Poly(2*N0*ell-V0,f,ell)]
    if data is None:
        hint=sp.nsolve([p.as_expr() for p in eq],(f,ell),(.25,.01),prec=70,tol=sp.Float('1e-60'),maxsteps=100)
        center=[sp.floor(x*10**50)/10**50 for x in hint]
        data={'center':list(map(str,center)),'radius':str(Q(1,10**40)),
              'penalty_band':[str(center[1]-Q(1,10**12)),str(center[1]+Q(1,10**12))]}
    center=list(map(Q,data['center']));radius=Q(data['radius']);band=tuple(map(Q,data['penalty_band']))
    assert 0<center[0]-radius<center[0]+radius<1 and 0<band[0]<center[1]-radius<center[1]+radius<band[1]
    ratio=contraction(eq,center,radius)
    bad=center.copy();bad[1]+=Q(1,10**6)
    try:contraction(eq,bad,radius)
    except ValueError:pass
    else:raise AssertionError('Accepted displaced axis-limit root')
    print('Exact axis-limit root',str(center[1]),flush=True)
    # For d<.01 the scalar bounds force .95<rho<1.25 and t<.0125.
    # A non-affine weak output loses outright. The opposite orientation
    # loses by assigning its larger residual to the more important feature.
    vv=v.subs(s,S);qq=1-S
    assert 3*vv/qq<Q(24,26)**2
    assert I*vv*Q(1,20)**2>2*vv*Q(95,100)*Q(1,100)**2
    assert I*qq/243>2*vv*Q(1,400)
    assert qq*(1-Q(28,1000))**3/3>vv
    assert (1-Q(1,400))**2>I/(1+I)
    # The surviving affine branch has strictly decreasing lambda(d)
    # on d>0, with endpoint exactly the selected lambda_loc. It cannot
    # be stationary at lambda_loc for any positive d<.01.
    rows={key:tuple(poly(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in systems().items()}
    counts=[]
    for key,(K,T,B) in rows.items():
        with stage('activation-threshold-global-exclusion',orientation=key[0],chamber=key[1]):
            print('Exclude finite threshold competitor',key,flush=True)
            active=VARS[:2] if key[1]=='++++' else VARS
            equations=[2*B.diff(x)*T-B*T.diff(x) for x in active]
            at={d:Q(1,2),f:Q(38,100),g:Q(1,2),ell:center[1]}
            J=sp.Matrix([[p.diff(x).eval(at) for x in active] for p in equations])
            if J.det()!=0:
                W=J.inv();equations=[sum((equations[j]*W[i,j] for j in range(len(active))),poly(0)) for i in range(len(active))]
            tests=[(K-I*vv)*T-B*B]+[sign*p for p in equations for sign in (-1,1)]
            counts.append(cover(tests,[(Q(1,100),Q(1)),unit,unit,band]))
    # Physical false global bound: axes do not win at the already certified
    # activation interface. Challenge this checker's actual cover routine.
    activation=json.loads((ROOT/'certificates'/'unequal-activation-transition-v2.json').read_text())
    c=list(map(Q,activation['proof_inputs']['center']))
    K,T,B=rows[0,'++-+'];false=(K-I*vv)*T-B*B
    pt=[c[0],c[1],Q(1),c[2]];tiny=[(z-Q(1,10**30),z+Q(1,10**30)) for z in pt]
    try:cover([false],tiny)
    except ValueError:pass
    else:raise AssertionError('Accepted false global axis optimum')
    assert Q(activation['proof_inputs']['penalty_band'][1])<center[1]-radius
    return {'status':'verified','scope':'continuous disappearance threshold; axes alone at and above threshold',
            'S':str(S),'I':str(I),'proof_inputs':data,'equations':[str(p.as_expr()) for p in eq],
            'root_contraction_ratio':str(ratio),'exclusion_leaves':sum(counts),'threshold_configurations':2,
            'affine_family_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'false_root_rejected':True,'false_axis_optimum_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report path')
    with stage('unequal-activation-ray-threshold'):
        result=verify(json.loads(args.input.read_text())['proof_inputs'] if args.input else None)
        files=[Path(__file__),Path(family.__file__),Path(__file__).with_name('check_unequal_internal_exchange.py'),
               Path(__file__).with_name('check_unequal_parameter_rectangle.py'),Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_symmetric_threshold_band.py'),Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Certified continuous unequal disappearance',args.report,flush=True)
