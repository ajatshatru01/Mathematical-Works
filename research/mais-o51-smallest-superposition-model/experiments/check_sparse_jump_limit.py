"""Bias-optimized sparse threshold quotient through second order at fixed ratio."""
from check_intermediate_disappearance import Q,sp,d,a,b,chamber_moment


def verify():
    q=sp.symbols("q")
    aa=1/(1+d*d)
    cc=1-aa
    t=d*aa
    A=B=0
    for alpha,beta,code in ((aa,q*cc/2,"++-+"),(cc,q*aa/2,"++--")):
        M=chamber_moment(1-q,a,-t,b,code)
        A+=M.subs({a:alpha,b:beta})
        B+=sp.diff(M,a).subs({a:alpha,b:beta})/2
    def coefficient(expr,n):
        return sp.factor(sp.diff(expr,q,n).subs(q,0)/sp.factorial(n))
    A1,A2=coefficient(A,1),coefficient(A,2)
    B1,B2=coefficient(B,1),coefficient(B,2)
    first=sp.factor((3*B1**2-A1)/(2*t*t))
    second=sp.factor((6*B1*B2-Q(9,4)*B1**2-A2)/(2*t*t))
    if first!=Q(1,3) or sp.factor(second-(3*d**3-4*d**2-d-18)/24)!=0:
        raise ValueError("Quotient expansion")
    if sp.factor(sp.diff(second,d)-(d-1)*(9*d+1)/24)!=0:
        raise ValueError("Ratio derivative")
    # Continue the weak output through the (++) signal-side corner as an
    # algebraic chamber extension. Only its derivatives at equality are used.
    weak_plus=chamber_moment(1-q,a,-t,b,"++-+")
    weak_minus=chamber_moment(1-q,a,-t,b,"++--")
    diff=weak_plus-weak_minus
    delta_A=diff.subs({a:cc,b:q*aa/2})
    delta_B=diff.diff(a).subs({a:cc,b:q*aa/2})/2
    assert coefficient(delta_A,1)==0 and coefficient(delta_B,1)==0
    common=sp.factor(second+(6*B1*coefficient(delta_B,2)-coefficient(delta_A,2))/(2*t*t))
    u,L=sp.symbols("u L")
    ratio=sp.sqrt((1-u)/(1+u))
    def imbalance_series(K,order):
        return sp.series((2*t*t*(L-K)).subs(d,ratio),u,0,order).removeO().expand()
    series=imbalance_series(common,5)
    assert series.coeff(u,1)==series.coeff(u,3)==0
    assert sp.simplify(series.coeff(u,2)+(24*L+25)/48)==0
    assert series.coeff(u,4)==-Q(19,192)
    assert imbalance_series(second,4).coeff(u,3)>0
    # Envelope derivative in q at the leading optimal biases. Expand the
    # scale-minimized common-chamber loss C - B^2/(A+2 lambda t^2).
    common_A=sp.Poly(A+delta_A,q)
    common_B=sp.Poly(B+delta_B,q)
    pitch=-Q(25,24)
    scale_den=[sp.factor(common_A.nth(j+1)+extra)
               for j,extra in enumerate((2*t*t/3,2*pitch*t*t,0))]
    scales=[]
    for j in range(3):
        known=sum(scales[i]*scale_den[j-i] for i in range(j))
        scales.append(sp.factor((common_B.nth(j+1)-known)/scale_den[0]))
    cubic=sp.factor(-sum(scales[i]*common_B.nth(3-i) for i in range(3)))
    # d'(0)=-1, d''(0)=1 in the normalized imbalance variable.
    assert sp.factor((cubic.diff(d,2)+cubic.diff(d)).subs(d,1)/2)==Q(141,128)
    weight=t**2
    stationary=sp.cancel(second+weight*second.diff(d)/weight.diff(d))
    slope=-(9*d**4+18*d**3+28*d*d+38*d+3)/(48*(1+d)**2)
    assert sp.cancel(stationary.diff(d)-slope)==0
    assert stationary.subs(d,0)==-Q(3,4) and stationary.subs(d,1)==-Q(25,24)
    print("fixed-ratio coefficients",first,second,flush=True)


if __name__=="__main__":
    verify()
