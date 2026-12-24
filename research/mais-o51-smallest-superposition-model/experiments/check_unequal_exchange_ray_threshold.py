"""Independent disappearance endpoint for the explicit unequal exchange ray."""
import argparse,json,hashlib,platform,sys
from pathlib import Path
from check_unequal_internal_exchange import contraction,interval
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit
from check_unequal_parameter_rectangle import systems,importance,ell
from integer_bernstein_cover import coefficients
from check_symmetric_threshold_band import cover
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g);AXES=(*VARS,ell)
def poly(x):return sp.Poly(x,*AXES)

def verify(data=None):
    S,I=Q(76339,100000),Q(99999999,100000000)
    rows={key:tuple(poly(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in systems().items()}
    axis=I*v.subs(s,S)
    K0,T0,B0=rows[0,'++--']
    equations=[2*B0.diff(x)*T0-B0*T0.diff(x) for x in VARS]+[(K0-axis)*T0-B0*B0]
    if data is None:
        print('Generating numerical hint for threshold root',flush=True)
        hint=sp.nsolve([p.as_expr() for p in equations],AXES,(.8472,.0977,.8891,.0391459),prec=70,tol=sp.Float('1e-60'),maxsteps=100)
        center=[sp.floor(x*10**50)/10**50 for x in hint]
        data={'center':list(map(str,center)),'radius':str(Q(1,10**40)),
              'box':[[str(c-Q(1,100000)),str(c+Q(1,100000))] for c in center[:3]],
              'penalty_band':[str(center[3]-Q(1,10**11)),str(center[3]+Q(1,10**11))]}
    center=list(map(Q,data['center']));radius=Q(data['radius'])
    box=[tuple(map(Q,p)) for p in data['box']];band=tuple(map(Q,data['penalty_band']))
    assert 0<band[0]<center[3]-radius<center[3]+radius<band[1]
    assert all(0<lo<center[j]-radius<center[j]+radius<hi<1 for j,(lo,hi) in enumerate(box))
    with stage('threshold-root-contraction'):
        ratio=contraction(equations,center,radius)
        bad=center.copy();bad[3]+=Q(1,10**6)
        try:contraction(equations,bad,radius)
        except ValueError:pass
        else:raise AssertionError('Accepted displaced false threshold root')
        assert interval(T0,center,radius)[0]>0 and interval(B0,center,radius)[0]>0
        assert interval(poly(d)*B0-T0/2,center,radius)[0]>0
        print('Threshold root and interference > 1/2 certified',flush=True)
    # Same exact small-ratio exclusion as the independent interior tie.
    vv=v.subs(s,S);qq=1-S
    assert 3*vv/qq<Q(24,26)**2
    assert I*vv*Q(1,20)**2>2*vv*Q(95,100)*Q(1,100)**2
    assert I*qq/243>2*vv*Q(1,400)
    assert qq*(1-Q(28,1000))**3/3>vv
    assert vv+2*band[0]-2*vv/Q(95,100)>0
    leaves=0
    for key,(K,T,B) in rows.items():
        with stage('threshold-global-exclusion',orientation=key[0],chamber=key[1]):
            print('Threshold global exclusion',key,flush=True)
            eq=[2*B.diff(x)*T-B*T.diff(x) for x in VARS]
            # Rational preconditioner, including on unwanted orientations.
            pt=({d:Q(1),f:Q('.11552'),g:Q('.11552')} if key[1]=='++-+' else dict(zip(VARS,center[:3])))
            pt[ell]=center[3]
            J=sp.Matrix([[p.diff(x).eval(pt) for x in VARS] for p in eq])
            if J.det()!=0:
                W=J.inv();eq=[sum((eq[j]*W[i,j] for j in range(3)),poly(0)) for i in range(3)]
            tests=[(K-axis)*T-B*B]+[sign*p for p in eq for sign in (-1,1)]
            region=[(Q(1,100),Q(1)),unit,unit,band]
            if key==(0,'++--'):
                for j,(lo,hi) in enumerate(box):
                    for part in ((region[j][0],lo),(hi,region[j][1])):
                        dom=region.copy();dom[j]=part;leaves+=cover(tests,dom)
                    region[j]=(lo,hi)
            else:
                leaves+=cover(tests,region)
    with stage('threshold-local-curvature'):
        T,B=T0,B0
        mat=[[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x).diff(y))*T*T
              +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
              +B*B*T.diff(x).diff(y)*T-2*B*B*T.diff(x)*T.diff(y)
              for y in VARS] for x in VARS]
        at=dict(zip(AXES,center))
        M=sp.Matrix([[p.eval(at) for p in row] for row in mat]);L,_=M.LDLdecomposition(hermitian=False);W=L.inv()
        bounds={}
        for i in range(3):
            for j in range(i,3):
                p=sum((mat[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),poly(0))
                arr,scale=coefficients(p,box+[band],with_scale=True)
                bounds[i,j]=Q(int(arr.min() if i==j else abs(arr).max()),scale)
        assert all(bounds[i,i]>0 for i in range(3))
        assert all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(3) for j in range(i+1,3))
    # A false axis-optimality claim at a smaller penalty is refuted by
    # this same positive-interference threshold shape with its scale fixed.
    false=poly(-1)
    try:cover([false],[unit]*4)
    except ValueError:pass
    else:raise AssertionError('Accepted false strict global sign')
    return {'status':'verified','S':str(S),'I':str(I),'scope':'exact disappearance threshold and all winners there',
            'proof_inputs':data,'equations':[str(p.as_expr()) for p in equations],
            'root_contraction_ratio':str(ratio),'exclusion_leaves':leaves,
            'threshold_configurations':4,'strong_feature':1,'chambers':['++-+','++--'],
            'false_root_rejected':True,'false_sign_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report path')
    data=json.loads(args.input.read_text())['proof_inputs'] if args.input else None
    with stage('unequal-exchange-ray-threshold'):
        result=verify(data)
        files=[Path(__file__),Path(__file__).with_name('check_unequal_internal_exchange.py'),
               Path(__file__).with_name('check_unequal_parameter_rectangle.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_symmetric_threshold_band.py'),Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Verified exchange-ray disappearance',args.report,flush=True)
