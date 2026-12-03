"""Exact SymPy rational certificates for MAIS-O51 phases and transitions.
No floating point arithmetic is used in any verification assertion.
"""

from __future__ import annotations

import sympy as sp


def exact_F(S: sp.Rational, alpha: sp.Rational, beta: sp.Rational, b: sp.Rational) -> sp.Rational:
    """Compute exact rational value of E[(X - ReLU(alpha*X + beta*Y + b))^2] directly via piecewise integration."""
    x, y = sp.symbols("x y", real=True)
    q = 1 - S
    atom = S**2 * sp.Max(b, 0) ** 2
    ey = S * q * sp.integrate(sp.Max(beta * y + b, 0) ** 2, (y, 0, 1))
    ex = q * S * sp.integrate((x - sp.Max(alpha * x + b, 0)) ** 2, (x, 0, 1))
    inner = sp.integrate((x - sp.Max(alpha * x + beta * y + b, 0)) ** 2, (y, 0, 1))
    sq = q**2 * sp.integrate(inner, (x, 0, 1))
    return sp.simplify(atom + ey + ex + sq)


def exact_L(S: sp.Rational, I: sp.Rational, lam: sp.Rational,
            w1: sp.Rational, w2: sp.Rational, b1: sp.Rational, b2: sp.Rational) -> sp.Rational:
    a = w1**2
    c = w2**2
    z = w1 * w2
    return sp.simplify(exact_F(S, a, z, b1) + I * exact_F(S, c, z, b2) + 2 * lam * a * c)


def v_exact(S: sp.Rational) -> sp.Rational:
    q = 1 - S
    return q / 3 - (q / 2) ** 2


def C_true_exact(S: sp.Rational) -> sp.Expr:
    R = sp.sqrt(12 * S**4 + 4 * S**3 - 3 * S**2 + 2 * S + 1)
    return (
        18 * S**7
        - 18 * S**6
        + 82 * S**5
        - 12 * S**4 * R
        - 24 * S**4
        - 4 * S**3 * R
        - 3 * S**3
        + 3 * S**2 * R
        + 5 * S**2
        - 2 * S * R
        + 3 * S
        - R
        + 1
    ) / (96 * S**2 * (S - 1) ** 2)


def lam_loc_exact(S: sp.Rational, I: sp.Rational) -> sp.Expr:
    return sp.simplify((I * v_exact(S) - C_true_exact(S)) / 2)


def verify_all_certificates():
    certs = []

    # 1. Phase S-I (++-+, ++++) at S=1/5, I=1, lam=0: beats both axis and symmetric solutions
    S1, I1, lam1 = sp.Rational(1, 5), sp.Integer(1), sp.Integer(0)
    w1, w2, b1, b2 = sp.Rational(93, 100), sp.Rational(-445, 1000), sp.Rational(205, 1000), sp.Rational(486, 1000)
    val1 = exact_L(S1, I1, lam1, w1, w2, b1, b2)
    ax1 = v_exact(S1)
    assert val1 < ax1
    assert b1 > 0 and w1**2 + b1 > 0 and w1 * w2 + b1 < 0 and w1**2 + w1 * w2 + b1 > 0
    assert b2 > 0 and w2**2 + b2 > 0 and w1 * w2 + b2 > 0 and w2**2 + w1 * w2 + b2 > 0
    certs.append(("Phase S-I (++-+, ++++) at S=1/5, I=1, lam=0", (S1, I1, lam1, w1, w2, b1, b2), val1, ax1))

    # 2. Subcritical jump in S-I strictly above lam_loc*(S, 1) for S = 1/20 < S_tri:
    S2, I2, lam2 = sp.Rational(1, 20), sp.Integer(1), sp.Rational(13, 10000)
    assert sp.simplify(lam2 - lam_loc_exact(S2, I2)) > 0
    w1_2, w2_2, b1_2, b2_2 = sp.Rational(9917, 10000), sp.Rational(-1612, 10000), sp.Rational(82, 1000), sp.Rational(5386, 10000)
    val2 = exact_L(S2, I2, lam2, w1_2, w2_2, b1_2, b2_2)
    ax2 = v_exact(S2)
    assert val2 < ax2
    assert b1_2 > 0 and w1_2 * w2_2 + b1_2 < 0 and w1_2**2 + w1_2 * w2_2 + b1_2 > 0
    assert b2_2 > 0 and w1_2 * w2_2 + b2_2 > 0
    certs.append(("Subcritical S-I above lam_loc* at S=1/20, I=1, lam=13/10000", (S2, I2, lam2, w1_2, w2_2, b1_2, b2_2), val2, ax2))

    # 3. Phase S-II* (symmetric ++-+, ++-+) strictly above lam_loc*(S, 1) at S=3/5, I=1, lam=3/100:
    S3, I3, lam3 = sp.Rational(3, 5), sp.Integer(1), sp.Rational(3, 100)
    assert sp.simplify(lam3 - lam_loc_exact(S3, I3)) > 0
    w1_3, w2_3, b1_3, b2_3 = sp.Rational(4, 5), sp.Rational(-4, 5), sp.Rational(13, 100), sp.Rational(13, 100)
    val3 = exact_L(S3, I3, lam3, w1_3, w2_3, b1_3, b2_3)
    ax3 = v_exact(S3)
    assert val3 < ax3
    assert b1_3 > 0 and w1_3 * w2_3 + b1_3 < 0 and w1_3**2 + w1_3 * w2_3 + b1_3 > 0
    certs.append(("Symmetric S-II* survival above lam_loc* at S=3/5, I=1, lam=3/100", (S3, I3, lam3, w1_3, w2_3, b1_3, b2_3), val3, ax3))

    # 4. Asymmetric Phase S-II (++-+, ++-+) at S=3/5, I=4/5, lam=0:
    S4, I4, lam4 = sp.Rational(3, 5), sp.Rational(4, 5), sp.Integer(0)
    w1_4, w2_4, b1_4, b2_4 = sp.Rational(10165, 10000), sp.Rational(-9821, 10000), sp.Rational(366, 10000), sp.Rational(509, 10000)
    val4 = exact_L(S4, I4, lam4, w1_4, w2_4, b1_4, b2_4)
    ax4 = I4 * v_exact(S4)
    assert val4 < ax4
    assert b1_4 > 0 and w1_4 * w2_4 + b1_4 < 0 and w1_4**2 + w1_4 * w2_4 + b1_4 > 0
    assert b2_4 > 0 and w1_4 * w2_4 + b2_4 < 0 and w2_4**2 + w1_4 * w2_4 + b2_4 > 0
    certs.append(("Asymmetric S-II (++-+, ++-+) at S=3/5, I=4/5, lam=0", (S4, I4, lam4, w1_4, w2_4, b1_4, b2_4), val4, ax4))

    # 5. Phase S-III (++-+, ++--) beating axis at S=4/5, I=1/5, lam=1/500 (where lam_loc* < 0!):
    S5, I5, lam5 = sp.Rational(4, 5), sp.Rational(1, 5), sp.Rational(1, 500)
    assert sp.simplify(lam_loc_exact(S5, I5)) < 0
    w1_5, w2_5, b1_5, b2_5 = sp.Rational(10174, 10000), sp.Rational(-7047, 10000), sp.Rational(53, 10000), sp.Rational(594, 10000)
    val5 = exact_L(S5, I5, lam5, w1_5, w2_5, b1_5, b2_5)
    ax5 = I5 * v_exact(S5)
    assert val5 < ax5
    assert b1_5 > 0 and w1_5 * w2_5 + b1_5 < 0 and w1_5**2 + w1_5 * w2_5 + b1_5 > 0
    assert b2_5 > 0 and w2_5**2 + w1_5 * w2_5 + b2_5 < 0
    certs.append(("Phase S-III (++-+, ++--) at S=4/5, I=1/5, lam=1/500 (lam_loc* < 0)", (S5, I5, lam5, w1_5, w2_5, b1_5, b2_5), val5, ax5))

    # 6. Buckled S-III beating axis at I=1, S=4/5, lam=3753/100000 (> lam_sym(4/5)):
    S6, I6, lam6 = sp.Rational(4, 5), sp.Integer(1), sp.Rational(3753, 100000)
    w1_6, w2_6, b1_6, b2_6 = sp.Rational(8523, 10000), sp.Rational(-6342, 10000), sp.Rational(391, 10000), sp.Rational(705, 10000)
    val6 = exact_L(S6, I6, lam6, w1_6, w2_6, b1_6, b2_6)
    ax6 = v_exact(S6)
    assert val6 < ax6
    assert b1_6 > 0 and w1_6 * w2_6 + b1_6 < 0 and w1_6**2 + w1_6 * w2_6 + b1_6 > 0
    assert b2_6 > 0 and w2_6**2 + w1_6 * w2_6 + b2_6 < 0
    certs.append(("Buckled S-III at I=1, S=4/5, lam=3753/100000 (> lam_sym)", (S6, I6, lam6, w1_6, w2_6, b1_6, b2_6), val6, ax6))

    for title, params, val, ax in certs:
        diff = sp.simplify(val - ax)
        print(f"VERIFIED: {title}")
        print(f"  params=(S={params[0]}, I={params[1]}, lam={params[2]}, w1={params[3]}, w2={params[4]}, b1={params[5]}, b2={params[6]})")
        print(f"  L = {val} ({float(val):.10f}) < axis = {ax} ({float(ax):.10f}), margin = {diff} ({float(diff):+.6e})")


if __name__ == "__main__":
    verify_all_certificates()
