"""Exact local stationary exchange seed at S2,I=1,lambda=0.

Does not infer global zero-penalty exhaustion from positive-penalty limits.
"""
import argparse,hashlib,json,platform
from pathlib import Path
from check_unequal_parameter_rectangle import systems,importance,ell,ROOT
from check_intermediate_disappearance import sp,Q,d,f,g,s,v
from check_unequal_internal_exchange import contraction,interval
from progress_log import stage
h=sp.Symbol('zero_exchange_h')
AXES=(d,f,g,h,s)
def poly(x):return sp.Poly(x,*AXES)

def verify(data=None):
    with stage('zero-exchange-equations'):
        K,T,B=[p.as_expr().subs({importance:1,ell:0}) for p in systems()[0,'++-+']]
        high={d:1,f:h,g:h}
        Th,Bh=[p.subs(high,simultaneous=True) for p in (T,B)]
        eq=[2*B.diff(x)*T-B*T.diff(x) for x in (d,f,g)]
        eq += [2*Bh.diff(h)*Th-Bh*Th.diff(h),B*B*Th-Bh*Bh*T]
        equations=list(map(poly,eq))
    if data is None:
        with stage('zero-exchange-proposal'):
            point=sp.nsolve(eq,AXES,['.56357','.41852','.822','.5854','.2936'],prec=75,tol=sp.Float('1e-65'),maxsteps=100)
            data={'center':[str(sp.floor(x*10**50)/10**50) for x in point],'radius':str(Q(1,10**40))}
    center=list(map(Q,data['center']));r=Q(data['radius']);at=dict(zip(AXES,center))
    with stage('zero-exchange-contraction'):
        ratio=contraction(equations,center,r)
        bad=center.copy();bad[-1]+=Q(1,10**6)
        try:contraction(equations,bad,r)
        except ValueError:pass
        else:raise AssertionError('False zero exchange accepted')
    signs={}
    def positive(p,label):
        lo,hi=interval(poly(p),center,r)
        if lo<=0:raise ValueError('Unresolved sign '+label)
        signs[label]=[str(lo),str(hi)]
    for x in (d,f,g,h):positive(x,str(x)+' positive');positive(1-x,str(x)+' below one')
    positive(s-Q('.29359'),'S2 lower bracket');positive(Q('.29361')-s,'S2 upper bracket')
    positive(T,'low scale denominator');positive(B,'low scale numerator')
    positive(Th,'high scale denominator');positive(Bh,'high scale numerator')
    positive(Bh*T-d*B*Th,'strict interference ordering')
    positive(B*B-(K-v)*T,'strict axis gap')
    # Optimized value S-derivatives, each multiplied by its denominator squared.
    lowS=sp.diff(K,s)*T*T-2*B*sp.diff(B,s)*T+B*B*sp.diff(T,s)
    highS=sp.diff(K,s)*Th*Th-2*Bh*sp.diff(Bh,s)*Th+Bh*Bh*sp.diff(Th,s)
    positive(lowS*Th*Th-highS*T*T,'low minus high value S derivative')
    Ki,Ti,Bi=[p.as_expr() for p in systems()[0,'++-+']]
    loss_gap=(2*sp.diff(Ki,importance)*Ti*Ti-4*Bi*sp.diff(Bi,importance)*Ti
              +2*Bi*Bi*sp.diff(Ti,importance)-Ki*Ti*Ti+Bi*Bi*Ti)
    positive(loss_gap.subs({importance:1,ell:0}),'low weak feature has larger loss')
    with stage('zero-exchange-full-Hessians'):
        xs=(d,f,g)
        H=[[ -(2*B.diff(x)*B.diff(y)+2*B*B.diff(x,y))*T*T
             +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
             +B*B*T.diff(x,y)*T-2*B*B*T.diff(x)*T.diff(y)
             for y in xs] for x in xs]
        for name,sub in [('low',{}),('high',high)]:
            mat=[[poly(p.subs(sub,simultaneous=True)) for p in row] for row in H]
            M=sp.Matrix([[p.eval(at) for p in row] for row in mat]);L,_=M.LDLdecomposition(hermitian=False)
            W=L.inv().applyfunc(lambda x:Q(round(float(x)*10**6),10**6));assert W.det()!=0
            bounds={}
            for i in range(3):
                for j in range(i,3):
                    p=sum((mat[k][l]*W[i,k]*W[j,l] for k in range(3) for l in range(3)),poly(0))
                    lo,hi=interval(p,center,r);bounds[i,j]=lo if i==j else max(abs(lo),abs(hi))
            assert all(bounds[i,i]>0 for i in range(3))
            assert all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(3) for j in range(i+1,3))
            signs[name+' Hessian']={str(k):str(x) for k,x in bounds.items()}
            print('PASSED full Hessian',name,flush=True)
    files=[Path(__file__),*[Path(__file__).with_name(n) for n in ('check_unequal_parameter_rectangle.py',
           'check_intermediate_disappearance.py','check_unequal_internal_exchange.py')]]
    from importlib.metadata import version
    return {'status':'verified','scope':'local stationary zero-exchange seed and transverse unfolding signs; global zero-penalty exhaustion not certified',
            'proof_inputs':data,'equations':[str(p.as_expr()) for p in equations],'contraction_ratio':str(ratio),
            'signs':signs,'false_root_rejected':True,
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
            'python':platform.python_version(),'versions':{'sympy':version('sympy')}}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report')
    with stage('zero-exchange-seed'):
        result=verify(json.loads(args.input.read_text())['proof_inputs'] if args.input else None)
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED local zero-exchange seed',args.report,flush=True)
