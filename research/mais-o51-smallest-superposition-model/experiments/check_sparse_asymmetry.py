"""Asymmetric threshold witness against all equal magnitudes in the sparse limit."""
from check_dense_equal_magnitude_exclusion import certify_at_positive_s
from check_equal_importance_restricted_crossing import Q,sp,s,h,q,v,threshold
from unified_loss import chamber_moment


def verify():
    ratio=Q(3,4)
    a=1/(1+ratio**2)
    c=1-a
    t=ratio*a
    signal=sp.Dummy("signal")
    A=B=0
    for alpha,bias,code in ((a,q*c/2,"++-+"),(c,q*a/2,"++--")):
        moment=chamber_moment(s,signal,-t,bias,code)
        A+=moment.subs(signal,alpha)
        B+=sp.diff(moment,signal).subs(signal,alpha)/2
    W=sp.cancel((B**2/(2*q/3-v)-A)/(2*t*t))
    # The checker for a half-open interval uses s as its first variable;
    # in the polynomial passed to it that variable denotes q=1-S.
    qmax=Q(21,100)
    if not (0<qmax*c/2<t<a and c+qmax*a/2<t):
        raise ValueError("Witness chamber")
    # A false extension to S=0.77 must lose to an explicit symmetric shape.
    test=Q(77,100)
    curve=threshold(-1,Q(1,2)).subs(s,test)
    if max(curve.subs(h,Q(j,1000)) for j in range(80,240))<=W.subs(s,test):
        raise ValueError("Negative control failed")
    for sign in (-1,1):
        cuts=sorted({0,-1,-sign,-1-sign})
        boxes=list(zip([None]+cuts,cuts+[None]))
        for left,right in boxes:
            sample=right-1 if left is None else left+1 if right is None else (sp.S(left)+right)/2
            gap=sp.cancel((W-threshold(sign,sample)).subs(s,1-s))
            if left is None or right is None:
                degree=sp.degree(sp.fraction(gap)[0],h)
                ray=right-h/(1-h) if left is None else left+h/(1-h)
                # Split near zero even when it starts an infinite ray.
                parts=[(gap.subs(h,ray)*(1-h)**degree,(0,1))]
            elif left==0:
                parts=[(gap.subs(h,s*h),(0,2)),
                       (gap.subs(h,2*s+(right-2*s)*h),(0,1))]
            else:
                parts=[(gap,(left,right))]
            for expr,Hbox in parts:
                num,den=sp.fraction(sp.cancel(expr))
                while num.subs(s,0).expand()==0:
                    num=sp.cancel(num/s)
                print(sign,left,right,certify_at_positive_s(num/den,[(0,qmax),Hbox]),flush=True)


if __name__=="__main__":
    verify()


