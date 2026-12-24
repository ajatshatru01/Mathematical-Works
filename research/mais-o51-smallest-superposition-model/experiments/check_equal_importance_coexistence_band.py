"""Rational certificate comparing a feasible witness with every axis approach."""
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "algebraic"), str(ROOT / "solver")]
from unified_loss import chamber_loss
from rational_bernstein import coefficients, bisect

Q = sp.Rational
S, h = sp.symbols("S h")
q = 1-S
mu = q/2
v = q/3-mu**2
BAND = (Q(5017,10000), Q(4,5))


def positive(poly, box):
    degrees, values = coefficients(sp.Poly(poly, S, h), box)

    def check(values, depth):
        if min(values.values()) > 0:
            return 1
        if depth == 36 or max(values.values()) <= 0:
            raise ValueError("Strict positivity failed")
        return sum(check(child, depth+1)
                   for child in bisect(degrees, values, depth % 2))
    return check(values, 0)


def direct_witness_loss(r, b):
    # Integrate prediction^2 - 2*X*prediction, then restore E[X^2].
    u, d = sp.symbols("u d")
    f = r*(u+d)
    uniform_pair = (sp.integrate((1+u)*f**2-(1+u)**2*f, (u,-d,0))
                    + sp.integrate((1-u)*f**2-(1-u**2)*f, (u,0,1)))
    one_atom = sp.integrate(f**2-2*u*f, (u,0,1)) + r**2*d**3/3
    return q/3 + S**2*b**2 + (S*q*one_atom+q**2*uniform_pair).subs(d,b/r)


def verify(band=BAND, zero_bias=False):
    r = Q(639,1000)
    b = Q(18524,100000)-Q(54,100)*(S-Q(1,2))
    if zero_bias:
        b = sp.S.Zero
    if not all(0 <= b.subs(S,s) < r for s in band):
        raise ValueError("Witness leaves its chamber")
    loss = chamber_loss(S,r,-r,b,"++-+")
    if sp.cancel(loss-direct_witness_loss(r,b)) != 0:
        raise ValueError("Direct expectation disagrees with chamber formula")
    witness = (v-2*loss)/(2*r**2)
    factor = q if zero_bias else 1
    print("positive quotient", positive(sp.cancel(witness/factor), [band, (0,1)]))
    if zero_bias:
        print("both signs, all slopes", positive(sp.cancel((2*witness-S*v)/q), [band,(0,1)]))
        return
    for sign in (-1,1):
        for lo,hi in [(-1,0),(0,1)]:
            mid = Q(lo+hi,2)

            def active(power, shift):
                return (h+shift)**power if mid+shift > 0 else 0

            atom = S*active(2,0)+q*(active(3,sign)-active(3,0))/(3*sign)
            reduced = q*(v+(h+sign*mu)**2/4)+S*atom-v
            gap = reduced+2*witness
            if sign == -1 and lo == 0:
                # This witness genuinely fails to separate the half slice.
                if gap.subs({S: Q(1,2), h: Q(81,1000)}) >= 0:
                    raise ValueError("Half-slice negative control failed")
            leaves = positive(gap,[band,(lo,hi)])
            print(sign, (lo,hi), leaves)


if __name__ == "__main__":
    verify()
    verify((Q(4,5),1), zero_bias=True)



