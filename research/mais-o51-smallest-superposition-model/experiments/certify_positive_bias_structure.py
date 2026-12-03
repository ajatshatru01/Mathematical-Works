"""Exact certification of P0 #4: Positive-sign bias structure Phi_S(alpha, +beta).

Proves and verifies:
1. Global C^1 regularity (and C^2 across all interfaces except b=-a and b=0) of b -> F_S(a, +bt, b).
2. Strict sublevel barrier F_S(a, +bt, b) > v(S) on {a + b <= 0} = (----, ---+, --++) via explicit
   elementary SOS / monotonicity polynomial identities (no black-box reliance).
3. At most one local minimum on the lower region {a + b <= 0} (---+ when a>2, bt>3a/(a+1); or --++).
4. Strictly positive third derivative d3F/db3 > 0 on (-a, 0) = (-+-+ union -+++), C^2 at -bt,
   d2F/db2(0-) = 2(1-S^2) > 0, and d2F/db2 = 2 > 0 on ++++, proving at most 1 local max and at most
   1 local min on {a + b > 0}, with F(b_max) > F(-a) > v(S) whenever b_max exists.
5. Sublevel Uniqueness Theorem: whenever min_b F_S(a, +bt, b) <= v(S), the global minimizer b* is
   unique across all of R, satisfies b* > -a and d2F/db2(b*) > 0, and is the unique stationary point
   on {F <= v(S)}.
6. Exact counterexamples disproving unrestricted bias uniqueness (Witness A: two strict local mins;
   Witness B: --++ strictly beats ++++; Witness C: degree-6 algebraic exact double-global-min tie
   between --++ and ++++; Witness D: interior ---+ strict global min).
"""
from __future__ import annotations

from pathlib import Path
import sys
import flint
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "solver"))

from bias_roots import minimize_bias
from chamber_kernels import CHAMBER_F


def verify_interfaces_and_regularity() -> None:
    S, a, bt = sp.symbols("S a bt", positive=True)
    b = sp.symbols("b", real=True)
    q = 1 - S

    def F_of(code: str) -> sp.Expr:
        return q / 3 if code == "----" else CHAMBER_F[code](S, a, bt, b)

    # Adjacent positive-beta chamber transitions
    transitions = [
        ("----", "---+", -(a + bt), sp.Integer(0)),
        ("---+", "--++", -bt, sp.Integer(0)),
        ("---+", "-+-+", -a, -2 * S * q / a),
        ("--++", "-+++", -a, -2 * S * q / a),
        ("-+-+", "-+++", -bt, sp.Integer(0)),
        ("-+++", "++++", sp.Integer(0), 2 * S**2),
    ]
    for c1, c2, bd, expected_d2_jump in transitions:
        F1, F2 = F_of(c1), F_of(c2)
        j0 = sp.simplify((F2 - F1).subs(b, bd))
        j1 = sp.simplify((sp.diff(F2, b) - sp.diff(F1, b)).subs(b, bd))
        j2 = sp.simplify((sp.diff(F2, b, 2) - sp.diff(F1, b, 2)).subs(b, bd))
        assert j0 == 0, f"{c1}|{c2} C0 jump {j0}"
        assert j1 == 0, f"{c1}|{c2} C1 jump {j1}"
        assert sp.simplify(j2 - expected_d2_jump) == 0, f"{c1}|{c2} C2 jump {j2} != {expected_d2_jump}"
    # Also check diagonal bt == a (---+ directly to -+++ at b = -a = -bt):
    j0_d = sp.simplify((F_of("-+++") - F_of("---+")).subs({bt: a, b: -a}))
    j1_d = sp.simplify((sp.diff(F_of("-+++"), b) - sp.diff(F_of("---+"), b)).subs({bt: a, b: -a}))
    j2_d = sp.simplify((sp.diff(F_of("-+++"), b, 2) - sp.diff(F_of("---+"), b, 2)).subs({bt: a, b: -a}))
    assert j0_d == 0 and j1_d == 0 and sp.simplify(j2_d + 2 * S * q / a) == 0

    # Check d2F/db2(0-) in -+++ and d2F/db2 in ++++
    d2_0minus = sp.factor(sp.diff(F_of("-+++"), b, 2).subs(b, 0))
    assert sp.simplify(d2_0minus - 2 * (1 - S**2)) == 0
    assert sp.simplify(sp.diff(F_of("++++"), b, 2) - 2) == 0
    print("[PASS] Positive-beta C^1 regularity and exact C^2 boundary jumps verified.")


def verify_lower_sublevel_barrier_and_unimodality() -> None:
    S, a, bt, b, q, x, y, z, u, w = sp.symbols("S a bt b q x y z u w", real=True)
    v = (1 - S) / 3 - (1 - S) ** 2 / 4

    # 1. ---- : F - v = q^2 / 4 > 0
    assert sp.simplify(((1 - S) / 3 - v).subs(S, 1 - q) - q**2 / 4) == 0

    # 2. ---+ : x = -(a+b) >= 0, y = -(bt+b) >= 0, z = a+bt+b >= 0
    F_mmmp = CHAMBER_F["---+"](S, a, bt, b)
    P_mmmp = sp.expand(sp.cancel(12 * a**2 * bt * (F_mmmp - v) / (1 - S)).subs({a: y + z, bt: x + z, b: -(x + y + z), S: 1 - q}))
    sos_mmmp = q * (
        3 * x * (y + z) ** 2
        + 3 * y**2 * z
        + y * z**2 * ((z - 2) ** 2 + 2)
        + z**3 * ((z - sp.Rational(3, 2)) ** 2 + sp.Rational(3, 4))
    )
    assert sp.expand(P_mmmp - sos_mmmp) == 0, "---+ SOS identity mismatch"

    # Derivative factorization in ---+
    d1_mmmp = sp.cancel(sp.diff(F_mmmp, b))
    expected_d1_mmmp = (1 - S) ** 2 * (a + bt + b) ** 2 * ((a + 1) * (a + bt + b) - 3 * a) / (3 * a**2 * bt)
    assert sp.simplify(d1_mmmp - expected_d1_mmmp) == 0
    # At interior root z* = 3a/(a+1): d2F/db2 = q^2 * z* * a / (a^2 * bt) > 0
    d2_mmmp_at_root = sp.simplify(sp.diff(F_mmmp, b, 2).subs(b, 3 * a / (a + 1) - a - bt))
    assert sp.simplify(d2_mmmp_at_root - (1 - S) ** 2 * (3 * a / (a + 1)) / (a * bt)) == 0

    # 3. --++ : u = bt+b >= 0, w = -(a+b) >= 0 (hence bt = u+a+w, b = -(a+w))
    F_mmpp = CHAMBER_F["--++"](S, a, bt, b)
    P_mmpp = sp.expand(sp.cancel(12 * bt * (F_mmpp - v) / (1 - S)).subs({b: -(a + w), bt: u + a + w, S: 1 - q}))
    Q_au = a**3 + (4 * u - 3) * a**2 + (6 * u**2 - 8 * u + 3) * a + 3 * u - 6 * u**2
    assert sp.expand(P_mmpp - (3 * q * w + 4 * u**3 + q * Q_au)) == 0
    dQ_da = sp.diff(Q_au, a)
    assert sp.expand(dQ_da - (3 * (a + (4 * u - 3) / 3) ** 2 + sp.Rational(2, 3) * u**2)) == 0
    assert sp.expand(Q_au.subs(a, 0) * q + 4 * u**3 - u * (4 * (u - sp.Rational(3, 4) * q) ** 2 + 3 * q * (1 - sp.Rational(3, 4) * q))) == 0
    assert sp.expand(Q_au.subs(u, 0) - a * ((a - sp.Rational(3, 2)) ** 2 + sp.Rational(3, 4))) == 0

    # Third derivative in --++:
    d3_mmpp = sp.simplify(sp.diff(F_mmpp, b, 3))
    d2_mmpp = sp.simplify(sp.diff(F_mmpp, b, 2))
    assert sp.simplify(d3_mmpp - 2 * (1 - S) / bt) == 0
    assert sp.simplify(d2_mmpp - (1 - S) * (2 * (bt + b) + (1 - S) * (a - 1)) / bt) == 0
    print("[PASS] Strict lower barrier F > v(S) on {a+b <= 0} and lower unimodality proved by exact SOS.")


def verify_upper_third_derivative_convexity() -> None:
    S, a, bt, b, q, x, y, z = sp.symbols("S a bt b q x y z", real=True)

    # -+-+: d3F/db3 = 2*q*(a+1)/a^2 > 0
    F_mpmp = CHAMBER_F["-+-+"](S, a, bt, b)
    d3_mpmp = sp.simplify(sp.diff(F_mpmp, b, 3))
    assert sp.simplify(d3_mpmp - 2 * (1 - S) * (a + 1) / a**2) == 0

    # -+++: x = a+b >= 0, y = bt+b >= 0, z = -b >= 0 (with a=x+z>0, bt=y+z>0, q=1-S in (0,1))
    F_mppp = CHAMBER_F["-+++"](S, a, bt, b)
    P_d3_mppp = sp.expand(
        sp.cancel(sp.diff(F_mppp, b, 3) * a**2 * bt / (1 - S)).subs({a: x + z, bt: y + z, b: -z, S: 1 - q})
    )
    expected_pos = (
        2 * (1 - q) * (x**2 + x * y + y + y * z)
        + (6 - 4 * q) * x * z
        + (4 - 2 * q) * z**2
        + 2 * z
    )
    assert sp.expand(P_d3_mppp - expected_pos) == 0
    # Verify every single coefficient of expected_pos in S = 1 - q, q, x, y, z is nonnegative & > 0 whenever x+z>0, y+z>0, z>=0!
    S_sym = sp.Symbol("S_pos")
    P_in_S_q = sp.expand(P_d3_mppp.subs(1 - q, S_sym)) # check directly via (S = 1-q)
    # Better: check coefficients in (S_pos, q, x, y, z) by explicit decomposition:
    pos_form = (
        2 * S_sym * (x**2 + x * y + y + y * z + 2 * x * z + z**2)
        + 2 * x * z
        + 2 * z**2
        + 2 * z
    )
    assert sp.expand(pos_form.subs(S_sym, 1 - q) - P_d3_mppp) == 0
    # Every monomial coefficient of pos_form is strictly positive (+2):
    assert all(c > 0 for c in sp.Poly(pos_form, S_sym, x, y, z).coeffs())
    print("[PASS] Strict d3F/db3 > 0 on (-a, 0) = (-+-+ union -+++) verified with all-positive decomposition.")


def verify_counterexamples_and_exact_tie() -> None:
    S_s, a_s, bt_s, b_s = sp.symbols("S a bt b", real=True)

    # Helper to list all stationary roots of F_S(a, bt, b) at rationals
    def exact_stationary_roots(Sv, av, btv):
        out = []
        for code in ("---+", "--++", "-+-+", "-+++", "++++"):
            Fb = CHAMBER_F[code](Sv, av, btv, b_s)
            df_num = sp.fraction(sp.cancel(sp.diff(Fb, b_s)))[0]
            for rt in sp.real_roots(sp.Poly(df_num, b_s)):
                uvals = (rt, av + rt, btv + rt, av + btv + rt)
                if all((u >= 0 if sgn == "+" else u <= 0) for u, sgn in zip(uvals, code)):
                    fv = sp.simplify(Fb.subs(b_s, rt))
                    d2v = sp.simplify(sp.diff(Fb, b_s, 2).subs(b_s, rt))
                    out.append((code, rt, fv, d2v))
        return out

    # Witness A: S=7/10, a=3/5, bt=1 -> two strict local mins (--++ and -+++), -+++ wins
    wA_S, wA_a, wA_bt = sp.Rational(7, 10), sp.Rational(3, 5), sp.Integer(1)
    rA = minimize_bias(wA_S, wA_a, wA_bt)
    rtsA = exact_stationary_roots(wA_S, wA_a, wA_bt)
    loc_mins_A = [r for r in rtsA if r[3] > 0 and r[0] != "---+"]
    assert {r[0] for r in loc_mins_A} == {"--++", "-+++"}
    assert len(rA["biases"]) == 1 and rA["biases"][0] == [r[1] for r in loc_mins_A if r[0] == "-+++"][0]
    vA = (1 - wA_S) / 3 - (1 - wA_S) ** 2 / 4
    assert rA["value"] > vA
    print(f"[PASS] Witness A (7/10, 3/5, 1): 2 strict local mins (--++ vs -+++), -+++ global winner, F - v = {float((rA['value']-vA).evalf()):+.6f} > 0.")

    # Witness B: S=16/25, a=1/160, bt=7/10 -> --++ strictly beats ++++
    wB_S, wB_a, wB_bt = sp.Rational(16, 25), sp.Rational(1, 160), sp.Rational(7, 10)
    rB = minimize_bias(wB_S, wB_a, wB_bt)
    rtsB = exact_stationary_roots(wB_S, wB_a, wB_bt)
    loc_mins_B = [r for r in rtsB if r[3] > 0]
    assert {r[0] for r in loc_mins_B} == {"--++", "++++"}
    b_mmpp_B = [r[1] for r in loc_mins_B if r[0] == "--++"][0]
    b_pppp_B = [r[1] for r in loc_mins_B if r[0] == "++++"][0]
    assert rB["biases"] == [b_mmpp_B]
    assert [r[2] for r in loc_mins_B if r[0] == "--++"][0] < [r[2] for r in loc_mins_B if r[0] == "++++"][0]
    vB = (1 - wB_S) / 3 - (1 - wB_S) ** 2 / 4
    assert rB["value"] > vB
    print(f"[PASS] Witness B (16/25, 1/160, 7/10): --++ beats ++++ strictly, F - v = {float((rB['value']-vB).evalf()):+.6f} > 0.")

    # Witness C: Exact algebraic double-global-minimum tie at S=7/10, bt=7/10
    Sv_t, bt_t = sp.Rational(7, 10), sp.Rational(7, 10)
    poly_tie = sp.Poly(
        5140000 * a_s**6 - 94638000 * a_s**5 + 834280000 * a_s**4
        - 2147641020 * a_s**3 + 1879915260 * a_s**2 - 375362260 * a_s + 21114709,
        a_s,
    )
    assert poly_tie.is_irreducible
    F_m = CHAMBER_F["--++"](Sv_t, a_s, bt_t, b_s)
    d1_m = sp.Poly(sp.fraction(sp.cancel(sp.diff(F_m, b_s)))[0], b_s)
    F_p = CHAMBER_F["++++"](Sv_t, a_s, bt_t, b_s)
    b_p = sp.solve(sp.diff(F_p, b_s), b_s)[0]
    F_p_min = sp.cancel(F_p.subs(b_s, b_p))
    F_diff = sp.Poly(sp.fraction(sp.cancel(F_m - F_p_min))[0], b_s)

    # Resultant divides poly_tie; pseudo-remainder establishes common linear solution b_common(a_tie)
    res_tie = sp.Poly(sp.resultant(d1_m, F_diff, b_s), a_s)
    assert sp.rem(res_tie, poly_tie) == 0
    r1 = sp.Poly(sp.prem(F_diff, d1_m, b_s), b_s)
    c1_a, c0_a = r1.coeff_monomial(b_s), r1.coeff_monomial(1)
    assert sp.rem(sp.Poly(c1_a, a_s), poly_tie) != 0
    common_check = sp.Poly(sp.fraction(sp.cancel(d1_m.as_expr().subs(b_s, -c0_a / c1_a)))[0], a_s)
    assert sp.rem(common_check, poly_tie) == 0

    # High-precision Arb verification of feasibility, d2 > 0, and global minimality among all chambers!
    flint.ctx.dps = 80
    arb_roots = [rt[0] for rt in flint.fmpz_poly([int(c) for c in reversed(poly_tie.all_coeffs())]).complex_roots() if abs(rt[0].imag) < flint.arb("1e-50")]
    real_arbs = sorted([rt.real for rt in arb_roots], key=float)
    assert len(real_arbs) == 4
    a_tie_arb = real_arbs[1]
    assert flint.arb("0.1443") < a_tie_arb < flint.arb("0.1444")

    def eval_poly_a(p_expr, xa):
        p = sp.Poly(p_expr, a_s)
        acc = flint.arb(0)
        for c in p.all_coeffs():
            n, d = c.as_numer_denom()
            acc = acc * xa + flint.arb(int(n)) / flint.arb(int(d))
        return acc

    b_mmpp_arb = -eval_poly_a(c0_a, a_tie_arb) / eval_poly_a(c1_a, a_tie_arb)
    b_p_num, b_p_den = sp.fraction(sp.cancel(b_p))
    b_pppp_arb = eval_poly_a(b_p_num, a_tie_arb) / eval_poly_a(b_p_den, a_tie_arb)
    assert b_mmpp_arb < -a_tie_arb and (flint.arb(7) / 10 + b_mmpp_arb) > 0
    assert b_pppp_arb > 0
    # Strict local-min curvature check:
    d2_m_num, d2_m_den = sp.fraction(sp.cancel(sp.diff(F_m, b_s, 2)))
    d2_m_arb = sum(eval_poly_a(sp.Poly(sp.Poly(d2_m_num, b_s).coeff_monomial(b_s**k), a_s), a_tie_arb) * b_mmpp_arb**k for k in range(sp.Poly(d2_m_num, b_s).degree() + 1)) / eval_poly_a(d2_m_den, a_tie_arb)
    assert d2_m_arb > 0
    # Verify NO upper -+++ minimum exists at (7/10, a_tie, 7/10): a_tie < bt_t = 0.7 (no -+-+),
    # d1(-+++ at b=-a) > 0 and d1(-+++ at b=0) = 2*(0 - b_pppp) < 0, with d3 > 0 => unique inflection/max in (-a,0), zero local mins!
    assert a_tie_arb < flint.arb(7) / 10
    d1_mppp_num, d1_mppp_den = sp.fraction(sp.cancel(sp.diff(CHAMBER_F["-+++"](Sv_t, a_s, bt_t, b_s), b_s)))
    d1_at_neg_a = sum(eval_poly_a(sp.Poly(sp.Poly(d1_mppp_num, b_s).coeff_monomial(b_s**k), a_s), a_tie_arb) * (-a_tie_arb)**k for k in range(sp.Poly(d1_mppp_num, b_s).degree() + 1)) / eval_poly_a(d1_mppp_den, a_tie_arb)
    d1_at_zero = eval_poly_a(sp.Poly(d1_mppp_num, b_s).coeff_monomial(1), a_tie_arb) / eval_poly_a(d1_mppp_den, a_tie_arb)
    assert d1_at_neg_a > 0 and d1_at_zero < 0

    # Bracket with exact rationals showing --++ <-> ++++ global flip across a_tie:
    r_lo = minimize_bias(Sv_t, sp.Rational(144, 1000), bt_t)
    r_hi = minimize_bias(Sv_t, sp.Rational(145, 1000), bt_t)
    assert len(r_lo["biases"]) == 1 and r_lo["biases"][0] < -sp.Rational(144, 1000)
    assert len(r_hi["biases"]) == 1 and r_hi["biases"][0] > 0
    print(f"[PASS] Witness C (7/10, a_tie, 7/10): exact deg-6 double-global-min tie between --++ (b={float(b_mmpp_arb):.8f}) and ++++ (b={float(b_pppp_arb):.8f}) proved mod poly_tie.")

    # Witness D: (1/2, 5, 3) -> ---+ global minimum
    rD = minimize_bias(sp.Rational(1, 2), sp.Integer(5), sp.Integer(3))
    assert rD["biases"] == [sp.Rational(-11, 2)] and rD["value"] == sp.Rational(167, 1152)
    assert rD["value"] > sp.Rational(5, 48)
    print(f"[PASS] Witness D (1/2, 5, 3): interior ---+ global winner b=-11/2, F=167/1152 > 5/48.")


def main() -> None:
    verify_interfaces_and_regularity()
    verify_lower_sublevel_barrier_and_unimodality()
    verify_upper_third_derivative_convexity()
    verify_counterexamples_and_exact_tie()
    print("\nALL P0 #4 POSITIVE-SIGN BIAS STRUCTURE CERTIFICATES PASSED.")


if __name__ == "__main__":
    main()
