from check_unequal_parameter_rectangle import systems,importance as W,ell as L,s,d,f,g,ROOT,sp,stage
from check_unequal_internal_exchange import contraction,interval
from progress_log import emit
import json,mpmath as mp
Q=sp.Rational
V=sp.Symbol('V');A=(d,f,g);X=(d,f,W,L,V);S=Q(4,5)
def gap(key):
    K,T,B=[p.as_expr().subs(s,S) for p in systems()[key]]
    return sp.Poly((K-V)*T-B**2,*A,W,L,V)
def equations():
    p=gap((0,'++-+'))
    ev=lambda z:sp.Poly(z.as_expr().subs(g,0),*X)
    h=[[ev(p.diff(i).diff(j)) for j in A] for i in A]
    a,b,c=h[0];_,e,t=h[1];u=h[2][2]
    return [ev(p),*[ev(p.diff(i)) for i in A],a*e*u+2*b*c*t-a*t*t-e*c*c-u*b*b]
def solve():
    eq=equations();mp.mp.dps=105
    fun=sp.lambdify(X,[p.as_expr() for p in eq],'mpmath',cse=True)
    root=mp.findroot(fun,(.893,.085,.999634,.036783,.05618),tol=mp.mpf('1e-95'),maxsteps=40)
    center=[Q(str(z)) for z in root];rad=Q(1,10**68)
    print([float(x) for x in center],flush=True)
    ratio=contraction(eq,center,rad)
    try:contraction(eq,[center[0]+Q(1,100000),*center[1:]],rad)
    except ValueError:pass
    else:raise AssertionError
    return dict(center=list(map(str,center)),radius=str(rad),ratio=str(float(ratio)))
if __name__=='__main__':
    with stage('exact-singular-root'):
        data=solve();path=ROOT/'experiments/output/singular-root-4-5.json'
        assert not path.exists();path.write_text(json.dumps(data))
    import numpy as np
    from scipy.optimize import minimize
    for key in systems():
        with stage('numerical-competitor-check',key=str(key)):
            K,T,B=[p.as_expr().subs(dict(zip((s,W,L),[S,*map(Q,data['center'][2:4])]))) for p in systems()[key]]
            val=K-B*B/T-Q(data['center'][4]);fun=sp.lambdify(A,[val,*[val.diff(x) for x in A]],'numpy',cse=True)
            def obj(x):
                y=fun(*x);return y[0],np.array(y[1:])
            r=min([minimize(obj,x,bounds=[(.0001,1),(0,1),(0,1)],jac=True,method='L-BFGS-B',options=dict(ftol=1e-15,gtol=1e-13)) for x in [[.9,.08,.01],[.95,.08,.04],[.9,.08,.95],[.5,.2,.5],[.99,.05,.05],[.3,.8,.5]]],key=lambda r:r.fun)
            print(key,r.fun,r.x,flush=True)
