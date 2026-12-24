"""Exact comparisons of local and equal-magnitude disappearance thresholds."""
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"solver"), str(ROOT/"algebraic")]
from rational_bernstein import coefficients, bisect
from unified_loss import chamber_moment

Q = sp.Rational
s, h, a = sp.symbols("s h a")
q = 1-s
mu = q/2
v = q/3-mu**2
den = 2*q/3-v
strip = (Q(1,2), Q(5017,10000))
sym_box = (Q(28,100), Q(30,100))
axis_box = (Q(78,1000), Q(83,1000))
# Opposite-sign atom contribution for h between zero and one.
local = (v-q*(v+(h-mu)**2/4)-s*(s*h**2+q*h**3/3))/2


def certify(expr, box):
    num, divisor = sp.fraction(sp.cancel(expr))
    for piece in (num, divisor):
        deg, vals = coefficients(sp.Poly(piece,s,h), box)
        def visit(values, depth):
            if min(values.values()) > 0:
                return
            if depth >= 24 or max(values.values()) <= 0:
                raise ValueError(f"Unproved sign on {box}")
            for child in bisect(deg, values, depth % 2):
                visit(child, depth+1)
        # Normalize sign by a single interior evaluation of the denominator.
        if divisor.subs({s:sum(box[0])/2,h:sum(box[1])/2}) < 0:
            vals = {i:-value for i,value in vals.items()}
        visit(vals,0)


def threshold(sign, sample):
    code = "".join("+" if sample+i>0 else "-" for i in (0,1,sign,1+sign))
    m = chamber_moment(s,a,sign,h,code)
    cross = sp.diff(m,a).subs(a,1)/2
    return sp.cancel(2*cross**2/den-m.subs(a,1))


def concave_maximum(expr, box, sparsity):
    curve = expr.subs(s,sparsity)
    slope = sp.diff(curve,h)
    lo,hi = box
    for _ in range(40):
        mid = (lo+hi)/2
        if slope.subs(h,mid)>0:
            lo=mid
        else:
            hi=mid
    lower = curve.subs(h,lo)
    return lower, lower+slope.subs(h,lo)*(hi-lo)


def verify():
    symmetric = threshold(-1,Q(1,2))
    for curve, box in [(symmetric,sym_box),(local,axis_box)]:
        slope = sp.diff(curve,h)
        certify(-sp.diff(slope,h),[strip,box])
        certify(slope.subs(h,box[0]),[strip,box])
        certify(-slope.subs(h,box[1]),[strip,box])
    certify(sp.diff(symmetric,s)-Q(7,100),[strip,sym_box])
    certify(Q(7,100)-sp.diff(local,s),[strip,axis_box])
    # Compare all other bias shapes against one feasible interior shape.
    reference = symmetric.subs(h,Q(29,100))
    for sign in (-1,1):
        cuts = sorted(set([0,-1,-sign,-1-sign]+(list(sym_box) if sign==-1 else [])))
        for left,right in zip([None]+cuts,cuts+[None]):
            if (left,right)==sym_box and sign==-1:
                continue
            sample = right-1 if left is None else left+1 if right is None else (sp.S(left)+right)/2
            gap = sp.cancel(reference-threshold(sign,sample))
            if left is None or right is None:
                # Map each unbounded ray to [0,1). Clear the pole at one.
                ray = right-h/(1-h) if left is None else left+h/(1-h)
                deg = sp.degree(sp.fraction(gap)[0],h)
                gap = sp.cancel(gap.subs(h,ray)*(1-h)**deg)
                box = (0,1)
            else:
                box = (left,right)
            certify(gap,[strip,box])
    def ordering(x):
        l,u=concave_maximum(symmetric,sym_box,x)
        m,n=concave_maximum(local,axis_box,x)
        if u<m:
            return -1
        if l>n:
            return 1
        raise ValueError("Unresolved value comparison")
    if (ordering(strip[0]),ordering(strip[1])) != (-1,1):
        raise ValueError("Missing crossing")
    lo,hi=strip
    for _ in range(22):
        mid=(lo+hi)/2
        if ordering(mid)>0:
            hi=mid
        else:
            lo=mid
    print("restricted crossing",lo,hi, float(lo),float(hi))


if __name__=="__main__":
    verify()
