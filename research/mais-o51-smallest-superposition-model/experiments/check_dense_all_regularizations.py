"""Uniform asymmetric competitor against all equal magnitudes at positive lambda."""
from check_equal_importance_restricted_crossing import (
    Q, s, h, a, q, mu, v, threshold, sp, chamber_moment, certify
)
from check_dense_equal_magnitude_exclusion import certify_at_positive_s
from unified_loss import chamber_loss


def verify():
    sparsities=(0,Q(1,4))
    aa=Q(7,8)
    t=Q(344,1000)+3*s/10
    b=Q(2325,10000)-14*s/100
    c=t*t/aa
    for positive in (b,t-b,aa-t,(1-c+t)*mu-t):
        certify(positive,[sparsities,(0,1)])
    E=chamber_loss(s,aa,-t,b,"++-+")+v*((1-c)**2+t**2)
    pivot=sp.cancel((v-E)/(2*t**2))
    certify(pivot,[sparsities,(0,1)])
    for sign in (-1,1):
        cuts=sorted({0,-1,-sign,-1-sign})
        for left,right in zip(cuts,cuts[1:]+[None]):
            sample=left+1 if right is None else (sp.S(left)+right)/2
            code="".join("+" if sample+i>0 else "-" for i in (0,1,sign,1+sign))
            M=chamber_moment(s,a,sign,h,code)
            A=M.subs(a,1)
            B=sp.diff(M,a).subs(a,1)/2
            gaps=[sp.cancel((2*q/3-E)*A-2*B**2),sp.cancel(pivot-threshold(sign,sample))]
            for gap in gaps:
                if left==cuts[0]:
                    # At the dead endpoint compare the original constant loss separately.
                    num,den=sp.fraction(gap)
                    while num.subs(h,left).expand()==0:
                        num=sp.cancel(num/(h-left))
                    gap=num/den
                if right is None:
                    degree=sp.degree(sp.fraction(gap)[0],h)
                    gap=sp.cancel(gap.subs(h,left+h/(1-h))*(1-h)**degree)
                    box=(0,1)
                else:
                    box=(left,right)
                certify_at_positive_s(gap,[sparsities,box])
            print(sign,code,"strict at both pivots",flush=True)
    certify(2*q/3-v,[sparsities,(0,1)])


if __name__=="__main__":
    verify()


