"""Exclude every rival above the certified unequal activation interface."""
import argparse,json,hashlib,platform,sys
from pathlib import Path
from check_unequal_internal_exchange import interval
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit,pieces
from check_symmetric_threshold_band import cover
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g);AXES=(*VARS,ell)
def poly(z):return sp.Poly(z,*AXES)

def checked(name):
    path=ROOT/'certificates'/name;r=json.loads(path.read_text());assert r['status']=='verified'
    for file,digest in r.get('source_hashes',{}).items():assert hashlib.sha256((ROOT/file).read_bytes()).hexdigest()==digest
    return r,hashlib.sha256(path.read_bytes()).hexdigest()

def verify():
    activation,ah=checked('unequal-activation-transition-v2.json')
    threshold,ch=checked('unequal-activation-ray-threshold-v1.json')
    family,fh=checked('unequal-affine-continuation-v1.json')
    band_record,bh=checked('unequal-activation-band-v2.json')
    assert band_record['transition_sha256']==ah
    S,I=Q(3,10),Q(99999,100000)
    band=(Q(band_record['penalty_band'][1]),Q(threshold['proof_inputs']['penalty_band'][1]))
    assert 0<band[0]<band[1]
    c=list(map(Q,activation['proof_inputs']['center']));radius=Q(activation['proof_inputs']['radius'])
    rows={key:tuple(poly(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in systems().items()}
    K0,T0,B0=rows[0,'++-+']
    small=lambda p:sp.Poly(p.as_expr().subs(g,1),d,f,ell)
    numerator=interval(small(poly(d)*B0),c,radius)[1]
    denominator=interval(small(T0),c,radius)[0]
    assert denominator>0
    tupper=sp.ceiling(numerator/denominator*10**12)/10**12
    print('Certified interference upper bound for every later global winner',tupper,flush=True)
    point={d:c[0],f:c[1],g:Q(1)}
    Tw,Bw=[poly(p.as_expr().subs(point)) for p in (T0,B0)]
    vv=v.subs(s,S);qq=1-S
    assert 3*vv/qq<Q(24,26)**2
    assert I*vv*Q(1,20)**2>2*vv*Q(95,100)*Q(1,100)**2
    assert I*qq/243>2*vv*Q(1,400)
    assert qq*(1-Q(28,1000))**3/3>vv
    assert (1-Q(1,400))**2>I/(1+I)
    _,As,Bs=next(z for z in pieces(-1,1,f) if z[0]=='++-+')
    counts=[]
    for key,(K,T,B) in rows.items():
        with stage('upper-ray-global-exclusion',orientation=key[0],chamber=key[1]):
            print('Exclude upper-ray rival',key,flush=True)
            active=VARS[:2] if key[1]=='++++' else VARS
            equations=[2*B.diff(x)*T-B*T.diff(x) for x in active]
            at={d:Q(1,2),f:Q(38,100),g:Q(99,100),ell:sum(band)/2}
            if key==(0,'++-+'):
                at={d:c[0],f:c[1],g:Q(1),ell:c[2]}
            J=sp.Matrix([[p.diff(x).eval(at) for x in active] for p in equations])
            if J.det()!=0:
                W=J.inv();equations=[sum((equations[j]*W[i,j] for j in range(len(active))),poly(0)) for i in range(len(active))]
            tests=[(K-I*vv)*T-B*B,(K-K0)*T*Tw+Bw*Bw*T-B*B*Tw,poly(d)*B-tupper*T]
            if key[1]=='++++':
                # A centered affine weak output requires b_weak>=rho*d.
                tests.append(poly(d)*B-poly((1-S)/2)*(T-B*poly(d*d)+B*poly(d)))
            if key[0]==1:
                _,Aw,Bweak=next(z for z in pieces(-1,d*d,g) if z[0]==key[1])
                delta=poly((vv-(1-S)/3) if key[1]=='++++' else 0)*T*T
                delta+=B*B*poly((Aw-As).subs(s,S))-2*B*T*poly((Bweak-Bs).subs(s,S))
                tests.append(delta)  # swapping strictly improves this orientation
            tests += [sign*p for p in equations for sign in (-1,1)]
            domain=[(Q(11,20) if key==(0,'++++') else Q(1,100),Q(1)),unit,unit,band]
            cuts=[band[0]]
            if key==(0,'++-+'):
                offset=Q(1,10**9)
                while c[2]+offset<band[1]:
                    cuts.append(c[2]+offset);offset*=10
            cuts.append(band[1])
            for left,right in zip(cuts,cuts[1:]):
                local=domain.copy();local[-1]=(left,right)
                counts.append(cover(tests,local,depth_limit=120))
                print('Upper-ray penalty panel passed',key,str(left),str(right),flush=True)
    # Remaining shapes are the unique feasible first-oriented affine curve
    # in d<11/20, already certified for every lambda between L and C.
    return {'status':'verified','scope':'global winners from activation through continuous disappearance and above',
            'S':str(S),'I':str(I),'penalty_band':list(map(str,band)),
            'interference_upper_bound':str(tupper),'exclusion_leaves':sum(counts),
            'activation_sha256':ah,'threshold_sha256':ch,'family_sha256':fh,'activation_band_sha256':bh,
            'winning_branch_below_threshold':'first-feature-strong affine-weak continuation',
            'configurations':2,'limitation':'Penalties below the activation neighborhood remain open.'}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report path')
    with stage('unequal-activation-upper-ray'):
        result=verify()
        files=[Path(__file__),Path(__file__).with_name('check_unequal_internal_exchange.py'),Path(__file__).with_name('check_unequal_parameter_rectangle.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),Path(__file__).with_name('check_symmetric_threshold_band.py'),
               Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Certified activation-to-disappearance upper ray',args.report,flush=True)
