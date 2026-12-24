"""Curvature in log weight ratio and bias difference on a symmetric neighborhood."""
from functools import lru_cache
from fractions import Fraction
from itertools import product

from flint import arb,ctx
from check_equal_importance_restricted_crossing import sp,s,a,h,chamber_moment
ctx.dps=40


def point(x):
    x=Fraction(x)
    return arb(x.numerator)/x.denominator


def interval(x,y):
    return point(x).union(point(y))


def kernels():
    M=chamber_moment(s,a,-1,h,"++-+")
    output=[]
    for F in (M,sp.diff(M,a)/2):
        Fa=a*sp.diff(F,a)
        terms=(F,Fa,sp.diff(F,h),a*sp.diff(Fa,a),sp.diff(Fa,h),sp.diff(F,h,2))
        def form(fun):
            # Exact polynomial numerators in Horner form with rational denominator.
            n,d=sp.fraction(sp.cancel(fun))
            return sp.horner(n,[h,a,s])/d
        output.extend(form(item) for item in terms)
    # A rational constant in emitted Python would be evaluated as a float.
    # Use SymPy's exact integer form and map rational powers of a via Arb.
    from sympy.printing.pycode import PythonCodePrinter
    class ArbPrinter(PythonCodePrinter):
        def _print_Rational(self,r):
            return f"(arb({int(r.p)})/{int(r.q)})"
    return sp.lambdify((s,a,h),output,modules={"arb":arb},printer=ArbPrinter(),cse=True)


def verify():
    jet=kernels()
    sa=interval("0.5","0.5017")
    q=1-sa
    den=q/3+q*q/4
    # Coordinates use d in [0.98,1] and both biases/t in [0.26,0.32].
    bounds=((Fraction("0.98"),Fraction(1)),(Fraction("0.26"),Fraction("0.32")),
            (Fraction("0.26"),Fraction("0.32")))
    @lru_cache(None)
    def values(ad,bb,inverse):
        alpha=interval(*ad)
        return jet(sa,1/alpha if inverse else alpha,interval(*bb))
    def visit(box,depth):
        d,b,c=box
        X=values(d,b,True); Y=values(d,c,False)
        B=X[6]+Y[6]
        U=X[7]-Y[7]; V=X[8]-Y[8]
        aa=(U*U+B*(X[9]+Y[9]))/den-(X[3]+Y[3])/2
        ab=(U*V+B*(X[10]+Y[10]))/den-(X[4]+Y[4])/2
        bb=(V*V+B*(X[11]+Y[11]))/den-(X[5]+Y[5])/2
        if aa<0 and aa*bb-ab*ab>0:
            return 1
        if depth>=30:
            raise ValueError("Curvature unresolved")
        j=depth%3
        lo,hi=box[j]; mid=(lo+hi)/2
        return sum(visit(box[:j]+(piece,)+box[j+1:],depth+1)
                   for piece in ((lo,mid),(mid,hi)))
    return visit(bounds,0)


if __name__=="__main__":
    print("strict negative curvature:",verify(),flush=True)
