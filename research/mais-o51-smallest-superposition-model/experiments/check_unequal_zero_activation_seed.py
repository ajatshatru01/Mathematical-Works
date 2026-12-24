"""Exact local seed at S1, I=1, lambda=0; not a global exhaustion claim."""
import argparse, hashlib, json, platform
from pathlib import Path
from check_unequal_parameter_rectangle import systems, importance, ell, ROOT
from check_intermediate_disappearance import sp,Q,d,f,g,s,v
from check_unequal_internal_exchange import contraction,interval
from check_low_activation_exchange import interface_field,V,N
from progress_log import stage

AXES=(d,f,s)
def poly(x): return sp.Poly(x,*AXES)

def verify(data=None):
    with stage('zero-activation-equations'):
        K,T,B=[p.as_expr() for p in systems()[0,'++-+']]
        eq=[2*B.diff(x)*T-B*T.diff(x) for x in (d,f,g)]
        sub={g:1,importance:1,ell:0}
        equations=[poly(p.subs(sub)) for p in eq]
    if data is None:
        with stage('zero-activation-proposal'):
            point=sp.nsolve([p.as_expr() for p in equations],AXES,
                            ['.53','.4','.2664'],prec=75,tol=sp.Float('1e-65'),maxsteps=100)
            data={'center':[str(sp.floor(x*10**50)/10**50) for x in point],
                  'radius':str(Q(1,10**40))}
    center=list(map(Q,data['center']));r=Q(data['radius']);at=dict(zip(AXES,center))
    with stage('zero-activation-root'):
        ratio=contraction(equations,center,r)
        bad=center.copy();bad[2]+=Q(1,10**6)
        try: contraction(equations,bad,r)
        except ValueError: pass
        else: raise AssertionError('False displaced activation seed accepted')
    signs={}
    def positive(p,label):
        lo,hi=interval(poly(p),center,r)
        if lo<=0: raise ValueError('Unresolved sign: '+label)
        signs[label]=[str(lo),str(hi)]
    for p,label in [(d,'positive ratio'),(1-d,'unequal magnitudes'),(f,'positive strong bias'),
                    (1-f,'strong chamber interior'),(s-Q('.26639'),'S1 lower bracket'),
                    (Q('.26641')-s,'S1 upper bracket'),(T.subs(sub),'positive scale denominator'),
                    (B.subs(sub),'positive scale numerator'),
                    ((B*B-(K-v)*T).subs(sub),'strict improvement over axes')]:
        positive(p,label)
    # R2-R1 at I=1 after scale minimization, multiplied by T^2.
    loss_difference=2*K.diff(importance)*T*T-4*B*B.diff(importance)*T+2*B*B*T.diff(importance)-K*T*T+B*B*T
    positive(loss_difference.subs(sub),'weak feature has strictly larger reconstruction loss')
    jac,tangent=interface_field()
    positive(jac.as_expr(),'positive interface Jacobian')
    slope=poly(N)*tangent(poly(V))-poly(V)*tangent(poly(N))
    positive(slope.as_expr(),'activation penalty increases with S')
    with stage('zero-activation-full-Hessian'):
        xs=(d,f,g)
        H=[[poly((-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x,y))*T*T
                  +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
                  +B*B*T.diff(x,y)*T-2*B*B*T.diff(x)*T.diff(y)).subs(sub))
             for y in xs] for x in xs]
        M=sp.Matrix([[p.eval(at) for p in row] for row in H])
        L,_=M.LDLdecomposition(hermitian=False)
        W=L.inv().applyfunc(lambda x:Q(round(float(x)*10**6),10**6));assert W.det()!=0
        bounds={}
        for i in range(3):
            for j in range(i,3):
                p=sum((H[k][l]*W[i,k]*W[j,l] for k in range(3) for l in range(3)),poly(0))
                lo,hi=interval(p,center,r);bounds[i,j]=lo if i==j else max(abs(lo),abs(hi))
        assert all(bounds[i,i]>0 for i in range(3))
        assert all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(3) for j in range(i+1,3))
        signs['full shape Hessian']={str(k):str(x) for k,x in bounds.items()}
    files=[Path(__file__),*[Path(__file__).with_name(n) for n in
           ('check_unequal_parameter_rectangle.py','check_intermediate_disappearance.py',
            'check_unequal_internal_exchange.py','check_low_activation_exchange.py','check_dense_stationary_shape.py')]]
    from importlib.metadata import version
    return {'status':'verified','scope':'local zero-penalty activation seed and continuation signs; global zero-penalty exhaustion not certified',
            'proof_inputs':data,'equations':[str(p.as_expr()) for p in equations],
            'contraction_ratio':str(ratio),'signs':signs,'false_root_rejected':True,
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
            'python':platform.python_version(),'versions':{'sympy':version('sympy')}}

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report')
    with stage('zero-activation-seed'):
        result=verify(json.loads(args.input.read_text())['proof_inputs'] if args.input else None)
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED local zero-activation seed',args.report,flush=True)
