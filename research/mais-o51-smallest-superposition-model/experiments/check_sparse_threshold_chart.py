"""Desingularized quotient of sparse threshold candidates with two active biases."""
from check_intermediate_disappearance import sp,Q,d,a,b,chamber_moment
from functools import lru_cache
x,e,y,z=sp.symbols("x e y z")
aa=1/(1+d*d)
cc=d*d*aa
tt=d*aa
def regular(expr):
    num,den=sp.fraction(sp.cancel(expr))
    assert den.subs({d:0,e:0,y:0,z:Q(1,2)})!=0
    return num/den
@lru_cache(maxsize=1)
def moments():
    A=B=0
    for alpha,beta,code in ((aa,y,"++-+"),(cc,z,"++--")):
        m=chamber_moment(1-x,a,-tt,b,code)
        sub={a:alpha,b:x*beta}
        A+=m.subs(sub)
        B+=m.diff(a).subs(sub)/2
    a1=sp.cancel((A/x-(aa**2+cc**2)/3)/x)
    b1=sp.cancel((B/x-Q(1,3))/x)
    return a1,b1
def verify():
    a1,b1=moments()
    A0,B0=[regular(p.subs(x,0)) for p in (a1,b1)]
    assert sp.cancel(aa**2+cc**2+2*tt**2-1)==0
    delta=d*d*e
    Arest,Brest=[regular(sp.cancel((p-p0)/x).subs(x,delta)) for p,p0 in ((a1,A0),(b1,B0))]
    # P=t^2 (Q-q/3)/q^2. Split P=P0+q*R without cancelling t.
    P0=sp.cancel((2*B0-Q(1,4)-A0)/2)
    K=(3*d**3-4*d*d-d-18)/24
    target=tt**2*K-((y-cc/2)**2+(z-aa/2)**2)/2
    assert sp.cancel(P0-target)==0
    B=B0+delta*Brest
    R=((2*Brest/3+B**2-(2*B0-Q(1,4))/4)/(Q(1,3)+delta/4)-Arest)/2
    origin={d:0,e:0,y:0,z:Q(1,2)}
    assert sp.factor(R.subs(origin))==-Q(1,8)
    assert K.diff(d).subs(d,0)==-Q(1,24)
    print("regular sparse chart, R(0)=-1/8, K'(0)=-1/24",flush=True)
if __name__=="__main__":
    verify()
