"""Audit asymptotic orders independently from the physical chamber loss."""
from audit_interior_radial import chamber_loss,sp,ROOT,stage,emit
from pathlib import Path
import hashlib,json,platform
t,r,w,A,X,Y,b,x,q=sp.symbols('t r w A X Y b x q')
def ideal(f,gens):
    num,den=sp.fraction(sp.cancel(f))
    assert den.subs(t,0).is_number and den.subs(t,0)!=0
    for e,v in sp.Poly(num,t,r,w).terms():
        if v:assert any(all(i>=j for i,j in zip(e,g)) for g in gens),(e,v,gens)
def run():
    with stage('physical-stationarity'):
        fs=[]
        for i,code in enumerate(('++-+','++--')):
            f=sp.cancel(chamber_loss(1-q,x,-t,b,code)/q)
            u=sp.cancel(f.subs({x:(A if i==0 else t*t/A),b:q*(X if i==0 else Y)}).subs(q,t*r))
            fs.append(u)
            emit('scalar',completed=i+1,total=2)
        z=[sp.cancel(fs[0].diff(X)/(t*r)),sp.cancel(fs[1].diff(Y)/(t*r)),sp.cancel((fs[0]+w*fs[1]).diff(A))]
        for f,v in zip(z,[2*X+A-1,2*Y-1,2*(A-1)/3]):
            assert sp.cancel(f.subs(t,0)-v)==0
        jac=sp.Matrix(z).jacobian((X,Y,A)).subs(t,0)
        assert jac.det()==sp.Rational(8,3)
    with stage('analytic-ideals'):
        a0=1-w*t*t
        trial={A:a0,X:0,Y:(1-t*t/a0)/2}
        orders=[[(2,0,0)],[(2,1,0),(1,2,0)],[(4,0,1),(2,1,0)]]
        for i,(f,order) in enumerate(zip(z,orders)):
            ideal(f.subs(trial),order)
            emit('residual',completed=i+1,total=3,order=order)
        try:ideal(z[0].subs(trial),[(3,0,0)])
        except AssertionError:pass
        else:raise AssertionError('false order accepted')
        for f,k in zip(z[:2],[0,2]):
            num,den=sp.fraction(sp.cancel(f.diff(A)))
            assert den.subs(t,0).subs(A,1)!=0
            assert all(not v or i[0]>=k for i,v in sp.Poly(num,t).terms())
    with stage('profile-weighted-orders'):
        F=sp.cancel((fs[0]+w*fs[1]).subs(trial))
        def E(f):return t*f.diff(t)-r*f.diff(r)
        U=w*(1-w)*t**4/3;V=(w/4-sp.Rational(1,6))*t**4*r
        W=w*t**3*r**2/3;Z=w*t**2*r**3/12
        P=sp.cancel(E(E(F))-2*E(F))
        for f in [P-(8*U+3*V+W-3*Z),E(P)-P-(24*U+6*V+6*Z)]:
            ideal(f-f.subs(r,0),[(3,3,1),(4,2,0),(5,1,0)])
            ideal(f.subs(r,0),[(6,0,1)])
        assert sp.cancel((fs[0]+fs[1]).subs(r,0)-(1-2*t*t+(A+t*t/A-1)**2)/3)==0
    return dict(status='exact transverse residual and weighted order checks',jacobian=str(jac.det()),orders=orders,false_cubic_order_rejected=True,python=platform.python_version(),sympy=sp.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/sparse-transverse-orders-v1.json';assert not out.exists()
    result=run();out.write_text(json.dumps(result,indent=2));print(json.dumps(result))
