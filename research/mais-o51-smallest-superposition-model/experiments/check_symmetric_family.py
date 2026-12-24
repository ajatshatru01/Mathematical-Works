"""Global one-dimensional classification of the equal-magnitude family."""
from check_intermediate_disappearance import Q,sp,s,h,a,q,v,chamber_moment,unit,positive_cover

M=chamber_moment(s,a,-1,h,"++-+")
A=M.subs(a,1)
B=sp.diff(M,a).subs(a,1)/2
r=sp.cancel(2*sp.diff(B,h)/sp.diff(A,h))
lam=sp.cancel(B/r-A)
V=sp.cancel(2*q/3-2*r*B)


def verify():
    def polynomial(expr):
        n,d=sp.fraction(sp.cancel(expr))
        if d.subs({h:Q(1,2),s:Q(1,2)})<0:
            n,d=-n,-d
        # Remove strictly positive factors on the open sparsity domain.
        for factor in (s,q):
            while sp.rem(d,factor,s)==0:
                d=sp.cancel(d/factor)
            while sp.rem(n,factor,s)==0:
                n=sp.cancel(n/factor)
        positive_cover([sp.Poly(d,h,s)],[unit,unit])
        return sp.Poly(n,h,s)
    for expr in (sp.diff(B,h),B):
        positive_cover([polynomial(expr)],[unit,unit])
    print("increasing at nonnegative regularization:",
          positive_cover([polynomial(sp.diff(lam,h)),polynomial(-lam)],[unit,unit]))
    print("initial and final signs",flush=True)
    for expr in (-lam.subs(h,0),lam.subs(h,1)):
        positive_cover([polynomial(expr)],[unit,unit])


if __name__=="__main__":
    verify()
