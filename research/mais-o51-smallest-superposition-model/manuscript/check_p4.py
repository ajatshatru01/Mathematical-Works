"""Exact consistency checks for Section 2. No optimization or global proof replay."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def row(s, a, b, t):
    """Risk of (a X + b - t Y)_+ for the trial, a,b,t positive."""
    q = 1 - s

    def moment(k, n, d):
        # E[X^n (a X + d)_+^k] including the mass at zero.
        lo = max(Q(0), -d/a)
        if lo >= 1:
            return Q(0)
        return s*(n == 0)*max(Q(0), d)**k + q*sum(
            comb(k, i)*d**(k-i)*a**i*(1-lo**(n+i+1))/(n+i+1)
            for i in range(k+1))

    def joint(k, n):
        # Integrate the uniform part of Y by its positive-part antiderivative.
        return (s*moment(k, n, b)
                + q*(moment(k+1, n, b)-moment(k+1, n, b-t))/(t*(k+1)))

    return q/3 - 2*joint(1, 1) + joint(2, 0)


def main():
    tex = (Path(__file__).parent / "sections/model.tex").read_text(encoding="utf8")
    s, importance, penalty = Q(3, 5), Q(9, 10), Q(1, 40)
    w, u = Q(9, 10), -Q(7, 10)
    t = -w*u
    q = 1-s
    v = q/3-q*q/4
    f = row(s, w*w, Q(9, 100), t)
    g = row(s, u*u, Q(3, 20), t)
    cost = f+importance*g+2*penalty*t*t
    gap = importance*v-cost
    check(importance*v == Q(21, 250) and gap == Q(372094489, 252105000000), "trial")
    check(r"\frac{%d}{%d}" % (gap.numerator, gap.denominator) in tex, "printed gap")
    check(cost/importance == g+f/importance+2*(penalty/importance)*t*t, "feature swap")
    check(v/50 == Q(7, 3750), "empty-ray axis value")
    print("Trial rows", f, g, "cost", cost, "gap", gap)

    # Inputs below are inherited orbit counts or boundary tests, not new solutions.
    # (I, winning off-axis orbits, best axis wins, physical count)
    cases = [(Q(1, 50), 0, True, 2), (1, 0, True, 4), (1, 3, True, 10),
             (1, 3, False, 6), (1, 640, True, 1284)]
    for i in (importance, 1/importance):
        cases.extend([(i, 1, False, 2), (i, 1, True, 4), (i, 0, True, 2)])
    for i, n, axis, expected in cases:
        check(2*(n+axis*(1+(i == 1))) == expected, "physical multiplicity")

    # Exhaust the signs of lambda-C in the two admissible cutoff regimes.
    tests = [(0, 1, False), (2, 1, False), (2, 2, False), (2, 2, True), (2, 3, False)]
    for c, lam, attained in tests:
        rows = (c == 0, 0 < lam < c, lam == c > 0 and not attained,
                lam == c > 0 and attained, lam > c > 0)
        check(sum(rows) == 1, "phase overlap or omission")
        axis, sharing = [(True, False), (False, True), (True, False),
                         (True, True), (True, False)][rows.index(True)]
        check(axis == (lam >= c), "axis membership")
        check(sharing == (lam < c or lam == c and attained), "opposite-sign existence")
    print(len(cases), "count checks and", len(tests), "phase cases passed.")


if __name__ == "__main__":
    main()
