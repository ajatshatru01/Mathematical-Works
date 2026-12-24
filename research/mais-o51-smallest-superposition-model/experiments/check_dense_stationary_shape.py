from check_central_rays import parts, P, d,f,g,s,Q,sp,v,q
from bernstein_separation import cover
one=next(z for z in parts(-1,1,f) if z[0]=="++-+")
_,A,B,D,N=[i.as_expr() if isinstance(i,sp.Poly) else i for i in one]
A+=v*(d**4+d**2)
B+=v*d*d
U=B*D-N*A
def polynomial(e):
    return sp.Poly(sp.cancel(e),d,f,s).clear_denoms()[1].primitive()[1]
E=sp.factor(d*(N*sp.diff(A,d)-2*D*sp.diff(B,d))+2*U)
balance=E
E=max((z for z,k in sp.factor_list(balance)[1]),key=lambda z:sp.degree(z,f))
if E.diff(f).subs({s:0,d:0,f:0})<0:E=-E
factor=sp.cancel(balance/(E*d*q))
assert factor.is_Rational and factor != 0
box=[(0,1),(0,1),(0,Q(1,4))]
def certify(label,tests,domain=box):
    print(label,cover([polynomial(t) for t in tests],domain),flush=True)
if __name__=="__main__":
    half=Q(11,20)
    # The fully active weak output uses its centered intercept; its smallest
    # preactivation is mu*(1-r*d*d+r*d)-r*d.
    weak=d*N-q*(D+N*(d-d*d))/2
    from unified_loss import chamber_loss
    t=Q(".344")+Q(".30")*s
    alpha=Q(7,8)
    trial=chamber_loss(s,alpha,-t,Q(".2325")-Q(".14")*s,"++-+")+v*((1-t*t/alpha)**2+t*t)
    energy,den=sp.fraction(sp.cancel(q/3+v-trial))
    assert all(c>=0 for c in sp.Poly(den,s).all_coeffs()) and den.subs(s,0)>0
    better=N*d*d*(energy*D-den*N*B)-den*t*t*U*D
    certify("physical ratio",[E,-E,-U,weak,(q/3)*D-N*B,better],[(half,Q(1)),(Q(0),Q(1)),(Q(0),Q(1,4))])
    shape=[(Q(0),half),(Q(0),Q(1)),(Q(0),Q(1,4))]
    certify("increasing f",[E,-E,sp.diff(E,f)],shape)
    certify("left f",[-E.subs(f,0)],shape)
    certify("right f",[E.subs(f,1)],shape)

