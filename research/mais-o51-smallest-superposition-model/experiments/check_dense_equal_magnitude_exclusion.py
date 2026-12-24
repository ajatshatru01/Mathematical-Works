"""Exclude equal weight magnitudes at the dense disappearance threshold."""
from check_equal_importance_restricted_crossing import (
    Q, s, h, mu, local, threshold, sp, coefficients, bisect
)


def certify_at_positive_s(expr, box):
    num,den=sp.fraction(sp.cancel(expr))
    if sp.degree(den,h)>0:
        raise ValueError("Unexpected bias denominator")
    denpoly=sp.Poly(den,s)
    if denpoly.count_roots(*box[0]):
        raise ValueError("Denominator vanishes")
    if den.subs(s,box[0][1])<0:
        num=-num
    deg,values=coefficients(sp.Poly(num,s,h),box)

    def visit(values, depth, open_left):
        if min(values.values())>=0:
            face=[v for (i,j),v in values.items() if i==deg[0]]
            if min(face)>0 and (open_left or min(values.values())>0):
                return 1
        if depth>=32:
            raise ValueError("Unproved dense comparison")
        axis=depth%2
        left,right=bisect(deg,values,axis)
        return visit(left,depth+1,open_left)+visit(right,depth+1,open_left and axis!=0)
    return visit(values,0,True)


def verify():
    reference=local.subs(h,mu)
    for sign in (-1,1):
        cuts=sorted({0,-1,-sign,-1-sign})
        for left,right in zip([None]+cuts,cuts+[None]):
            sample=right-1 if left is None else left+1 if right is None else (sp.S(left)+right)/2
            gap=sp.cancel(reference-threshold(sign,sample))
            if left is None or right is None:
                ray=right-h/(1-h) if left is None else left+h/(1-h)
                degree=sp.degree(sp.fraction(gap)[0],h)
                gap=sp.cancel(gap.subs(h,ray)*(1-h)**degree)
                box=(0,1)
            else:
                box=(left,right)
            print(sign,left,right,certify_at_positive_s(gap,[(0,Q(134,1000)),box]))


if __name__=="__main__":
    verify()
