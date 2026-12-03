"""Certified fixed-parameter global optimizer for MAIS-O51 (Phase 2).

Supports exact rational and algebraic parameters (S, I, lam), handles all 72
chamber systems (both interference signs and all closed activation boundaries),
rigorously certifies small-t axis neighborhoods (including lambda >= lambda_loc*),
uses bug-free Arb interval pruning + 4D Krawczyk/LDLT isolation + exact algebraic
resolution for interfaces, singular/repeated roots, and positive-dimensional
components, performs exact algebraic comparisons across all candidates and the axis
optimum, recovers all symmetry-related global minimizers, and classifies the 5
Task 2.4 outcomes without ever breaking ties arbitrarily.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import math
import sys
import time
from typing import Any

import flint
from flint import arb, arb_mat
from scipy.optimize import minimize
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "experiments"))
sys.path.insert(0, str(ROOT / "solver"))

from algebraic_core import (
    AlgebraicValueSpec,
    ExactAlgebraicEnv,
    UnresolvedAlgebraicComparison,
    arb_to_rat_bounds,
    compare_algebraic_values,
    exact_sign,
    rat_interval_to_arb,
    rat_to_arb,
)
from chamber_kernels import (
    CHAMBER_DFB_B_COEFFS,
    CHAMBER_F,
    CHAMBER_F_B_COEFFS,
    CHAMBER_GRAD,
    CHAMBER_HESS,
    NEGATIVE_CODES,
    POSITIVE_CODES,
)
from exact_elim import (
    certify_root_algebraic_match,
    solve_chamber_box_algebraic,
)
from unified_loss import chamber_loss, exact_loss_all_regimes


def _arb_to_outer_floats(x: arb) -> tuple[float, float]:
    """Outward-rounded IEEE float enclosure [lo_f, hi_f] guaranteed to contain arb x."""
    lo = math.nextafter(float(x.lower()), -math.inf)
    hi = math.nextafter(float(x.upper()), math.inf)
    return lo, hi


def _iv_from_floats(lo: float, hi: float) -> arb:
    if lo > hi:
        raise ValueError(f"Empty interval [{lo}, {hi}]")
    return arb(lo).union(arb(hi))


def _hull(intervals: list[arb]) -> arb:
    u = intervals[0]
    for x in intervals[1:]:
        u = u.union(x)
    return u


def _exact_s0_expr(S_e: sp.Expr, alpha_e: sp.Expr) -> sp.Expr:
    q = 1 - S_e
    mu = q / 2
    if exact_sign(alpha_e - 1) <= 0:
        return sp.cancel((1 - alpha_e) * mu)
    return sp.cancel(-(alpha_e * (alpha_e - 1)) / (alpha_e + 1))


def _s0_interval(S: arb, q: arb, mu: arb, alpha_iv: arb) -> arb:
    """Exact monotone enclosure of s0(alpha) over alpha_iv."""
    alo = arb(alpha_iv.lower())
    ahi = arb(alpha_iv.upper())

    def _pt(a: arb) -> arb:
        if a <= arb(1):
            return (1 - a) * mu
        if a >= arb(1):
            return -(a * (a - 1)) / (a + 1)
        return ((1 - a) * mu).union(-(a * (a - 1)) / (a + 1))

    return _pt(ahi).union(_pt(alo))


def exact_L_rational(
    S,
    I,
    lam,
    w1,
    w2,
    b1,
    b2,
) -> sp.Expr:
    """Compute exact objective L(w1, w2, b1, b2) via verified unified_loss across all regimes."""
    S_e, I_e, lam_e, w1_e, w2_e, b1_e, b2_e = map(sp.sympify, (S, I, lam, w1, w2, b1, b2))
    a = sp.cancel(w1_e**2)
    c = sp.cancel(w2_e**2)
    z = sp.cancel(w1_e * w2_e)
    return sp.cancel(exact_loss_all_regimes(S_e, a, z, b1_e) + I_e * exact_loss_all_regimes(S_e, c, z, b2_e) + 2 * lam_e * a * c)


def _find_exact_witness_upper_bound(
    env: ExactAlgebraicEnv, A_axis_expr: sp.Expr, A_axis_arb: arb
) -> tuple[sp.Expr, AlgebraicValueSpec, dict | None]:
    """Use fast float search strictly as a heuristic to generate an exact rational axis-beating witness."""
    from exact_objective import objective as float_obj

    S_iv, I_iv, lam_iv = env.params_arb(60)
    Sf, If, lmf = float(S_iv.mid()), float(I_iv.mid()), float(lam_iv.mid())
    q_f = 1.0 - Sf
    mu_f = q_f / 2.0
    T_f = math.sqrt(max(float(A_axis_arb.mid()), 1e-12) / (2.0 * max(lmf, 1e-15)))

    starts = [
        [0.85, -0.85, 0.12, 0.12],
        [0.95, -min(0.45, T_f), 0.15, 0.35],
        [1.0, -min(0.20, T_f), 0.04, 0.30],
        [1.0, -min(0.05, T_f), 0.01, mu_f],
        [0.9, -min(0.65, T_f), 0.05, 0.08],
        [0.6, -min(0.6, T_f), 0.1, 0.1],
        [0.8, min(0.5, T_f), -0.05, 0.1],
        [1.0, -min(0.8, T_f), 0.02, 0.05],
    ]
    best_float = float(A_axis_arb.lower())
    best_x = None
    bnds = [(0.0, 15.0), (-8.0, 8.0), (-5.0, 3.0), (-5.0, 3.0)]
    for x0 in starts:
        try:
            res = minimize(
                lambda p: float_obj(Sf, If, lmf, p[0], p[1], p[2], p[3]),
                x0,
                method="L-BFGS-B",
                bounds=bnds,
                options={"ftol": 1e-15, "gtol": 1e-13},
            )
            if res.fun < best_float and abs(res.x[0] * res.x[1]) > 1e-7:
                best_float = float(res.fun)
                best_x = tuple(float(v) for v in res.x)
        except Exception:
            pass
    if best_x is not None:
        for denom_lim in (10**7, 10**5, 10**4):
            wr = tuple(sp.Rational(Fraction(v).limit_denominator(denom_lim)) for v in best_x)
            if wr[0] * wr[1] == 0:
                continue
            val_expr = exact_L_rational(env.S, env.I, env.lam, *wr)
            if env.exact_sign(val_expr - A_axis_expr) < 0:
                return (
                    val_expr,
                    AlgebraicValueSpec(kind="expr", expr=val_expr),
                    {"weights_and_biases": [str(x) for x in wr], "loss": str(val_expr)},
                )
    return A_axis_expr, AlgebraicValueSpec(kind="expr", expr=A_axis_expr), None


def _arb_pow_int(x: arb, e: int) -> arb:
    """Compute exact integer power x**e via binary exponentiation without midpoint-zero nan."""
    if e == 0:
        return arb(1)
    if e < 0:
        return arb(1) / _arb_pow_int(x, -e)
    res = arb(1)
    base = x
    k = e
    while k:
        if k & 1:
            res = res * base
        k >>= 1
        if k:
            base = base * base
    return res


def _arb_sq(x: arb) -> arb:
    """Sharp interval square [min x^2, max x^2] over interval x without zero-midpoint nan."""
    if x > arb(0) or x < arb(0):
        lo_a = arb(abs(x).lower())
        hi_a = arb(abs(x).upper())
        return (lo_a * lo_a).union(hi_a * hi_a)
    m = arb.max(abs(arb(x.lower())), abs(arb(x.upper())))
    return arb(0).union(m * m)


@lru_cache(maxsize=1)
def _small_t_tail_polynomials() -> dict:
    """Precompute exact symbolic rescaled tail polynomials P0, C_red, Q_rem, Hessians, and c3/c4 as fast term tuples."""
    S_s, I_s, lam_s, k_s, th_s, t_s = sp.symbols("S I lam k th t", real=True)
    q = 1 - S_s
    mu = q / 2
    v = q / 3 - mu**2
    a = 1 + t_s * k_s
    c = t_s**2 / a
    b1 = t_s * th_s
    # Note z = -t_s, so (1 - c - z)*mu = (1 - c + t_s)*mu
    b2 = (1 - c + t_s) * mu
    k0_expr = sp.Rational(3, 4) * (q - 2 * th_s)
    syms6 = (S_s, I_s, lam_s, k_s, th_s, t_s)

    def _compile_terms(expr: sp.Expr) -> tuple[tuple[tuple[int, ...], sp.Rational], ...]:
        expr = sp.expand(expr)
        if expr == 0:
            return ()
        p = sp.Poly(expr, *syms6)
        return tuple((tuple(int(e) for e in mon), sp.Rational(coef)) for mon, coef in p.terms())

    def _compile_th_poly(expr: sp.Expr) -> tuple[tuple[tuple[tuple[int, ...], sp.Rational], ...], ...]:
        p_th = sp.Poly(sp.expand(expr), th_s)
        deg = max(p_th.degree(), 0)
        return tuple(_compile_terms(p_th.nth(d)) for d in range(deg + 1))

    out: dict[str, Any] = {}
    for code in ("++-+", "-+-+"):
        F1 = CHAMBER_F[code](S_s, a, -t_s, b1)
        F2 = CHAMBER_F["++++"](S_s, c, -t_s, b2)
        L = F1 + I_s * F2 + 2 * lam_s * t_s**2
        ratio = sp.cancel((L - I_s * v) / t_s**2)
        P0 = sp.cancel(ratio.subs(t_s, 0))
        C_red = sp.expand(P0.subs(k_s, k0_expr))
        rem = sp.cancel((ratio - P0) / t_s)
        r_num, r_den = sp.fraction(rem)
        out[code] = {
            "P0": _compile_terms(P0),
            "P0_expr": P0,
            "C_red": _compile_terms(C_red),
            "C_red_th_poly": _compile_th_poly(C_red),
            "C_red_expr": C_red,
            "dC_red": _compile_terms(sp.diff(C_red, th_s)),
            "d2C_red": _compile_terms(sp.diff(C_red, th_s, 2)),
            "rem_num": _compile_terms(r_num),
            "rem_den": _compile_terms(r_den),
        }
        if code == "++-+":
            c3 = sp.expand(rem.subs(t_s, 0))
            rem2 = sp.cancel((rem - c3) / t_s)
            r2_num, r2_den = sp.fraction(rem2)
            c4 = sp.expand(rem2.subs(t_s, 0))
            rem3 = sp.cancel((rem2 - c4) / t_s)
            r3_num, r3_den = sp.fraction(rem3)
            out["++-+_extra"] = {
                "c3_expr": c3,
                "c3": _compile_terms(c3),
                "grad_c3": (_compile_terms(sp.diff(c3, k_s)), _compile_terms(sp.diff(c3, th_s))),
                "hc3": (
                    _compile_terms(sp.diff(c3, k_s, 2)),
                    _compile_terms(sp.diff(c3, k_s, th_s)),
                    _compile_terms(sp.diff(c3, th_s, 2)),
                ),
                "grad_c3_exprs": (sp.expand(sp.diff(c3, k_s)), sp.expand(sp.diff(c3, th_s))),
                "rem2_num": _compile_terms(r2_num),
                "rem2_den": _compile_terms(r2_den),
                "c4_expr": c4,
                "c4": _compile_terms(c4),
                "grad_c4": (_compile_terms(sp.diff(c4, k_s)), _compile_terms(sp.diff(c4, th_s))),
                "rem3_num": _compile_terms(r3_num),
                "rem3_den": _compile_terms(r3_den),
                "H0": (
                    _compile_terms(sp.diff(P0, k_s, 2)),
                    _compile_terms(sp.diff(P0, k_s, th_s)),
                    _compile_terms(sp.diff(P0, th_s, 2)),
                ),
                "H0_exprs": (
                    sp.expand(sp.diff(P0, k_s, 2)),
                    sp.expand(sp.diff(P0, k_s, th_s)),
                    sp.expand(sp.diff(P0, th_s, 2)),
                ),
            }
    out["syms"] = syms6
    return out


def _eval_sym_tail(terms: tuple, S_iv: arb, I_iv: arb, k_iv: arb, th_iv: arb, t_iv: arb | None = None, lam_iv: arb | None = None) -> arb:
    vals = (S_iv, I_iv, lam_iv if lam_iv is not None else arb(0), k_iv, th_iv, t_iv if t_iv is not None else arb(0))
    tot = arb(0)
    for mon, cr in terms:
        term = arb(int(cr.p)) / arb(int(cr.q))
        for val, e in zip(vals, mon):
            if e:
                term *= _arb_pow_int(val, e)
        tot += term
    return tot


def _local_bifurcation_quantities(env: ExactAlgebraicEnv, include_c4: bool = False) -> dict[str, sp.Expr]:
    S_e, I_e = env.S, env.I
    q = 1 - S_e
    mu = q / 2
    v = q / 3 - mu**2
    R = sp.sqrt(12 * S_e**4 + 4 * S_e**3 - 3 * S_e**2 + 2 * S_e + 1)
    th_star = (R - (q + 4 * S_e**2)) / (4 * S_e * q)
    k_star = sp.Rational(3, 4) * (q - 2 * th_star)
    C_true = (18 * S_e**7 - 18 * S_e**6 + 82 * S_e**5 - 24 * S_e**4 - 3 * S_e**3 + 5 * S_e**2 + 3 * S_e + 1 - R**3) / (96 * S_e**2 * q**2)
    lam_loc = (I_e * v - C_true) / 2
    c3_star = 2 * I_e * v * k_star - q**2 * (1 - th_star) ** 4 / 6
    out = {
        "th_star": th_star,
        "k_star": k_star,
        "C_true": C_true,
        "lam_loc": lam_loc,
        "c3_star": c3_star,
    }
    if include_c4:
        data = _small_t_tail_polynomials()
        S_s, I_s, _, k_s, th_s, _ = data["syms"]
        ex = data["++-+_extra"]
        sub_star = {S_s: S_e, I_s: I_e, k_s: k_star, th_s: th_star}
        H00 = ex["H0_exprs"][0].subs(sub_star)
        H01 = ex["H0_exprs"][1].subs(sub_star)
        H11 = ex["H0_exprs"][2].subs(sub_star)
        g0 = ex["grad_c3_exprs"][0].subs(sub_star)
        g1 = ex["grad_c3_exprs"][1].subs(sub_star)
        detH = H00 * H11 - H01**2
        c4_star = ex["c4_expr"].subs(sub_star)
        out["c4_red"] = c4_star - (H11 * g0**2 - 2 * H01 * g0 * g1 + H00 * g1**2) / (2 * detH)
    return out


def _generate_local_witness(env: ExactAlgebraicEnv, A_axis_expr: sp.Expr, local: dict[str, sp.Expr]) -> tuple[sp.Expr, AlgebraicValueSpec, dict] | None:
    """Construct an exact rational witness beating axis when lambda <= lambda_loc* (and c3 < 0 at equality)."""
    k_iv = env.to_arb(local["k_star"], dps=50)
    th_iv = env.to_arb(local["th_star"], dps=50)
    q_iv = 1 - env.to_arb(env.S, dps=50)
    mu_iv = q_iv / 2
    k_r = sp.Rational(Fraction(float(k_iv.mid())).limit_denominator(10**6))
    th_r = sp.Rational(Fraction(float(th_iv.mid())).limit_denominator(10**6))
    mu_r = sp.Rational(Fraction(float(mu_iv.mid())).limit_denominator(10**6))

    for p in range(3, 45):
        t_r = sp.Rational(1, 2**p)
        a_r = 1 + k_r * t_r
        if a_r <= 0:
            continue
        # Two exact rational Babylonian steps near sqrt(a_r) so w1_rat^2 = a_r + O(t_r^4)
        w1_rat = 1 + sp.Rational(1, 2) * k_r * t_r
        if w1_rat <= 0:
            w1_rat = sp.Rational(1)
        w1_rat = (w1_rat + a_r / w1_rat) / 2
        w1_rat = (w1_rat + a_r / w1_rat) / 2
        w2_rat = -t_r / w1_rat
        a_actual = w1_rat**2
        c_r = t_r**2 / a_actual
        b1_rat = th_r * t_r
        b2_rat = (1 - c_r + t_r) * mu_r
        val_expr = exact_L_rational(env.S, env.I, env.lam, w1_rat, w2_rat, b1_rat, b2_rat)
        if env.exact_sign(val_expr - A_axis_expr) < 0:
            return (
                val_expr,
                AlgebraicValueSpec(kind="expr", expr=val_expr),
                {"weights_and_biases": [str(w1_rat), str(w2_rat), str(b1_rat), str(b2_rat)], "loss": str(val_expr)},
            )
    return None


def _certify_small_t_tail(env: ExactAlgebraicEnv, local: dict[str, sp.Expr], lam_cmp_loc: int, dps: int = 60) -> float | None:
    """Certify an explicit positive t_tail > 0 such that L > I*v on 0 < t <= t_tail (for normalized I <= 1).

    Covers lambda > lambda_loc*, lambda == lambda_loc* with c3 > 0, and tricritical c3 == 0 with c4_red > 0.
    """
    flint.ctx.dps = max(flint.ctx.dps, dps)
    S_iv, I_iv, lam_iv = env.params_arb(dps)
    q_iv = 1 - S_iv
    mu_iv = q_iv / 2
    v_iv = q_iv / 3 - q_iv * q_iv / 4
    axis_iv = I_iv * v_iv

    # Step 1: Outer a-region and structural conditions for t_outer
    t_outer = 1.0 / 32.0
    is_I1 = env.exact_sign(env.I - 1) == 0
    a0_iv = None if is_I1 else (1 - I_iv.sqrt())
    for _ in range(40):
        t_iv = arb(t_outer)
        ok = True
        if is_I1:
            if not (v_iv / 16 + (1 - t_iv) ** 2 * v_iv > axis_iv):
                ok = False
        else:
            assert a0_iv is not None
            if a0_iv < arb(3) / 4:
                c1 = (t_iv * t_iv) / a0_iv
                if not (c1 < arb(1) and (v_iv / 16 + I_iv * (1 - c1) ** 2 * v_iv > axis_iv)):
                    ok = False
        c2 = arb(4) / 5 * t_iv * t_iv
        if not (c2 < arb(1) and (q_iv / 243 + I_iv * (1 - c2) ** 2 * v_iv > axis_iv)):
            ok = False
        cmax = arb(4) / 3 * t_iv * t_iv
        if not ((1 - cmax) * mu_iv - 2 * t_iv - cmax > arb(0)):
            ok = False
        if not ((arb(3) / 4 - 6 * t_iv) > arb(0)):
            ok = False
        if not ((5 + mu_iv) * t_iv < arb(9) / 28):
            ok = False
        if ok:
            break
        t_outer *= 0.5
    else:
        return None

    t_box = _iv_from_floats(0.0, t_outer)
    data = _small_t_tail_polynomials()

    # Verify strict convexity d^2(C_red)/dth^2 > 0 on [0, 1] and d(C_red_-+-+)/dth < 0 on [-5, 0]
    th_01 = _iv_from_floats(0.0, 1.0)
    th_neg = _iv_from_floats(-5.0, 0.0)
    s_shift = S_iv - arb(1) / 8
    d2C_iv = (4 * S_iv * q_iv * th_01 + 4 * (s_shift * s_shift) + arb(15) / 16) / 2
    dC_neg_iv = (q_iv / 2) * th_neg - (q_iv * q_iv) / 4
    if not (d2C_iv > arb(0) and dC_neg_iv < arb(0)):
        return None

    th_star_iv = env.to_arb(local["th_star"], dps=max(dps, 100))
    k_star_iv = env.to_arb(local["k_star"], dps=max(dps, 100))
    lam_loc_iv = env.to_arb(local["lam_loc"], dps=max(dps, 100))

    # Scalar univariate coefficients of C_red(th) evaluated once without th-cancellation
    cred_coeffs = {
        code_c: [_eval_sym_tail(ct, S_iv, I_iv, arb(0), arb(0), lam_iv=lam_iv) for ct in data[code_c]["C_red_th_poly"]]
        for code_c in ("++-+", "-+-+")
    }

    def _eval_cred_scalar(code_c: str, th_pt: arb) -> arb:
        val = arb(0)
        for cj in reversed(cred_coeffs[code_c]):
            val = val * th_pt + cj
        return val

    def _cred_lb_1d(code_c: str, tl: float, thh: float) -> arb:
        if code_c == "-+-+":
            return _eval_cred_scalar("-+-+", arb(thh))
        if arb(thh) < th_star_iv:
            return _eval_cred_scalar("++-+", arb(thh))
        if arb(tl) > th_star_iv:
            return _eval_cred_scalar("++-+", arb(tl))
        return 2 * (lam_iv - lam_loc_iv)

    def _p0_lb_cell(code_c: str, kl: float, kh: float, tl: float, thh: float) -> arb:
        diff_k = _iv_from_floats(kl, kh) - (arb(3) / 4) * (q_iv - 2 * _iv_from_floats(tl, thh))
        return (q_iv / 3) * _arb_sq(diff_k) + _cred_lb_1d(code_c, tl, thh)

    def _certify_cells_pos(
        init_cells: list[tuple[str, float, float, float, float]],
        t_iv_cur: arb,
        max_cells: int = 3500,
        min_w: float = 0.005,
    ) -> bool:
        stk = list(init_cells)
        iters = 0
        while stk and iters < max_cells:
            iters += 1
            code_c, kl, kh, tl, thh = stk.pop()
            if kl >= kh or tl >= thh:
                continue
            k_iv = _iv_from_floats(kl, kh)
            th_iv = _iv_from_floats(tl, thh)
            den_iv = _eval_sym_tail(data[code_c]["rem_den"], S_iv, I_iv, k_iv, th_iv, t_iv=t_iv_cur)
            if den_iv > arb(0):
                p0_lb = _p0_lb_cell(code_c, kl, kh, tl, thh)
                num_iv = _eval_sym_tail(data[code_c]["rem_num"], S_iv, I_iv, k_iv, th_iv, t_iv=t_iv_cur)
                if p0_lb + t_iv_cur * (num_iv / den_iv) > arb(0):
                    continue
            if max(kh - kl, thh - tl) <= min_w:
                return False
            if kh - kl >= thh - tl:
                km = 0.5 * (kl + kh)
                stk.extend([(code_c, kl, km, tl, thh), (code_c, km, kh, tl, thh)])
            else:
                tm = 0.5 * (tl + thh)
                stk.extend([(code_c, kl, kh, tl, tm), (code_c, kl, kh, tm, thh)])
        return not stk

    if lam_cmp_loc > 0:
        margin_iv = 2 * env.to_arb(env.lam - local["lam_loc"], dps=max(dps, 100))
        if not (margin_iv > arb(0)):
            return None
        all_cells = [("-+-+", -4.0, 4.0, -5.0, 0.0), ("++-+", -4.0, 4.0, 0.0, 1.0)]
        t_cand = t_outer
        for _ in range(18):
            if _certify_cells_pos(all_cells, _iv_from_floats(0.0, t_cand)):
                return t_cand
            t_cand *= 0.5
        return None

    # Critical case: lambda == lambda_loc*
    c3_cmp = env.exact_sign(local["c3_star"])
    if c3_cmp < 0:
        return None  # Should have been handled by _generate_local_witness

    ks_f, ths_f = float(k_star_iv.mid()), float(th_star_iv.mid())
    delta_th = min(0.025, 0.4 * ths_f, 0.4 * (1.0 - ths_f))
    delta_k = min(3.0 * delta_th, 1.0)
    if delta_th <= 1e-6:
        return None
    D_k = _iv_from_floats(ks_f - delta_k, ks_f + delta_k)
    D_th = _iv_from_floats(ths_f - delta_th, ths_f + delta_th)

    # First certify inner neighborhood D = D_k x D_th -> t_in_tail
    ex = data["++-+_extra"]
    H00 = _eval_sym_tail(ex["H0"][0], S_iv, I_iv, D_k, D_th)
    H01 = _eval_sym_tail(ex["H0"][1], S_iv, I_iv, D_k, D_th)
    H11 = _eval_sym_tail(ex["H0"][2], S_iv, I_iv, D_k, D_th)
    trH = H00 + H11
    detH = H00 * H11 - H01 * H01
    if not (H00 > arb(0) and detH > arb(0)):
        return None
    discH = trH * trH - 4 * detH
    lam_min_H = 0.5 * (trH - (discH if discH >= arb(0) else arb(0).union(discH.upper())).sqrt())
    if not (lam_min_H > arb(0)):
        return None

    t_in_tail = t_outer
    outer_cells = [
        ("-+-+", -4.0, 4.0, -5.0, 0.0),
        ("++-+", -4.0, 4.0, 0.0, ths_f - delta_th),
        ("++-+", -4.0, 4.0, ths_f + delta_th, 1.0),
        ("++-+", -4.0, ks_f - delta_k, ths_f - delta_th, ths_f + delta_th),
        ("++-+", ks_f + delta_k, 4.0, ths_f - delta_th, ths_f + delta_th),
    ]

    if c3_cmp > 0:
        c3_iv = env.to_arb(local["c3_star"], dps=max(dps, 100))
        gc0 = _eval_sym_tail(ex["grad_c3"][0], S_iv, I_iv, D_k, D_th)
        gc1 = _eval_sym_tail(ex["grad_c3"][1], S_iv, I_iv, D_k, D_th)
        G_c3 = (gc0 * gc0 + gc1 * gc1).sqrt()
        r2_num = _eval_sym_tail(ex["rem2_num"], S_iv, I_iv, D_k, D_th, t_iv=t_box)
        r2_den = _eval_sym_tail(ex["rem2_den"], S_iv, I_iv, D_k, D_th, t_iv=t_box)
        if not (r2_den > arb(0)):
            return None
        r2_iv = r2_num / r2_den
        neg_r2 = arb(0) if r2_iv >= arb(0) else arb.max(arb(0), -r2_iv)
        c_t2 = (G_c3 * G_c3) / (2 * lam_min_H) + neg_r2
        if float(c_t2.upper()) > 0.0:
            t_in_tail = min(t_outer, float((c3_iv / c_t2).lower()) * 0.9)
        if t_in_tail <= 0.0:
            return None
        t_cand = t_in_tail
        for _ in range(20):
            if _certify_cells_pos(outer_cells, _iv_from_floats(0.0, t_cand), min_w=min(0.005, 0.25 * delta_th)):
                return t_cand
            t_cand *= 0.5
        return None

    # c3 == 0: check c4_red > 0
    if "c4_red" not in local:
        local = _local_bifurcation_quantities(env, include_c4=True)
    if env.exact_sign(local["c4_red"]) <= 0:
        return None
    for sub_delta_th in (delta_th, 0.005, 0.001, 0.0002):
        if sub_delta_th > delta_th:
            continue
        sub_delta_k = min(3.0 * sub_delta_th, delta_k)
        D_k2 = _iv_from_floats(ks_f - sub_delta_k, ks_f + sub_delta_k)
        D_th2 = _iv_from_floats(ths_f - sub_delta_th, ths_f + sub_delta_th)
        H00_2 = _eval_sym_tail(ex["H0"][0], S_iv, I_iv, D_k2, D_th2)
        H01_2 = _eval_sym_tail(ex["H0"][1], S_iv, I_iv, D_k2, D_th2)
        H11_2 = _eval_sym_tail(ex["H0"][2], S_iv, I_iv, D_k2, D_th2)
        hc3_norm = arb(0)
        for hc3_terms in ex["hc3"]:
            val = abs(_eval_sym_tail(hc3_terms, S_iv, I_iv, D_k2, D_th2))
            hc3_norm += val * val
        hc3_norm = hc3_norm.sqrt()
        gc4_0 = _eval_sym_tail(ex["grad_c4"][0], S_iv, I_iv, D_k2, D_th2)
        gc4_1 = _eval_sym_tail(ex["grad_c4"][1], S_iv, I_iv, D_k2, D_th2)
        rad_d = (arb(sub_delta_k) * arb(sub_delta_k) + arb(sub_delta_th) * arb(sub_delta_th)).sqrt()
        c4_shift = (gc4_0 * gc4_0 + gc4_1 * gc4_1).sqrt() * rad_d
        g0_star = _eval_sym_tail(ex["grad_c3"][0], S_iv, I_iv, k_star_iv, th_star_iv)
        g1_star = _eval_sym_tail(ex["grad_c3"][1], S_iv, I_iv, k_star_iv, th_star_iv)
        c4_star_iv = _eval_sym_tail(ex["c4"], S_iv, I_iv, k_star_iv, th_star_iv)
        r3_num = _eval_sym_tail(ex["rem3_num"], S_iv, I_iv, D_k2, D_th2, t_iv=t_box)
        r3_den = _eval_sym_tail(ex["rem3_den"], S_iv, I_iv, D_k2, D_th2, t_iv=t_box)
        if not (r3_den > arb(0)):
            continue
        r3_iv = r3_num / r3_den
        sub_outer = [
            ("-+-+", -4.0, 4.0, -5.0, 0.0),
            ("++-+", -4.0, 4.0, 0.0, ths_f - sub_delta_th),
            ("++-+", -4.0, 4.0, ths_f + sub_delta_th, 1.0),
            ("++-+", -4.0, ks_f - sub_delta_k, ths_f - sub_delta_th, ths_f + sub_delta_th),
            ("++-+", ks_f + sub_delta_k, 4.0, ths_f - sub_delta_th, ths_f + sub_delta_th),
        ]
        t_cand = t_outer
        for _ in range(25):
            if t_cand <= 0.0:
                break
            tc_iv = arb(t_cand)
            A00 = H00_2 - tc_iv * hc3_norm
            A11 = H11_2 - tc_iv * hc3_norm
            detA = A00 * A11 - H01_2 * H01_2
            if A00 > arb(0) and detA > arb(0):
                quad_term = (A11 * (g0_star * g0_star) - 2 * H01_2 * g0_star * g1_star + A00 * (g1_star * g1_star)) / (2 * detA)
                coeff_t2 = c4_star_iv - c4_shift - quad_term + tc_iv * r3_iv
                if coeff_t2 > arb(0):
                    if _certify_cells_pos(sub_outer, _iv_from_floats(0.0, t_cand), min_w=min(0.005, 0.25 * sub_delta_th)):
                        return t_cand
            t_cand *= 0.5
    return None


def _compatible_codes(alpha_iv: arb, z_iv: arb, b_iv: arb, sign: int) -> list[str]:
    codes = NEGATIVE_CODES if sign < 0 else POSITIVE_CODES
    corners = (b_iv, alpha_iv + b_iv, z_iv + b_iv, alpha_iv + z_iv + b_iv)
    out = []
    for code in codes:
        if code == "----":
            continue
        ok = True
        for val, sym in zip(corners, code):
            if sym == "+" and val < arb(0):
                ok = False
                break
            if sym == "-" and val > arb(0):
                ok = False
                break
        if ok:
            out.append(code)
    return out


def _chamber_b_domain(alpha_iv: arb, z_iv: arb, code: str, bound_cap: arb | None = None) -> tuple[arb, arb] | None:
    """Return outer interval [blo, bhi] of b where code can hold on alpha_iv x z_iv."""
    cap = bound_cap if bound_cap is not None else (abs(alpha_iv) + abs(z_iv) + arb(100))
    shifts = (arb(0), alpha_iv, z_iv, alpha_iv + z_iv)
    lo = -arb(cap.upper())
    hi = arb(cap.upper())
    for sh, sym in zip(shifts, code):
        if sym == "+":
            lo_cand = -arb(sh.upper())
            if lo_cand > lo:
                lo = lo_cand
        else:
            hi_cand = -arb(sh.lower())
            if hi_cand < hi:
                hi = hi_cand
    if lo > hi:
        return None
    return lo, hi


def _eval_poly_b(coeffs: tuple, b_val: arb) -> arb:
    res = arb(0)
    for c in reversed(coeffs):
        res = res * b_val + arb(c)
    return res


def _solve_cubic_monotone_arb(dcoeffs: list[arb], blo: arb, bhi: arb) -> list[arb]:
    """Fast certified root isolation on [blo, bhi] for degree-3 polynomial dcoeffs without acb_poly.roots()."""
    c0, c1, c2, c3 = dcoeffs
    if c3.contains(0):
        # Fallback to interval bisection of dF/db on [blo, bhi]
        lo_f, hi_f = _arb_to_outer_floats(blo.union(bhi))
        stk = [(lo_f, hi_f)]
        out = []
        iters = 0
        while stk and iters < 256:
            iters += 1
            bl, bh = stk.pop()
            biv = _iv_from_floats(bl, bh)
            dv = _eval_poly_b(tuple(dcoeffs), biv)
            if not dv.contains(0):
                continue
            if bh - bl <= 1e-10:
                out.append(biv)
            else:
                bm = 0.5 * (bl + bh)
                if bl < bm < bh:
                    stk.extend([(bl, bm), (bm, bh)])
                else:
                    out.append(biv)
        out.extend(_iv_from_floats(l, h) for l, h in stk)
        return out

    # Critical points of 3*c3*b^2 + 2*c2*b + c1 = 0
    blo_f, _ = _arb_to_outer_floats(blo)
    _, bhi_f = _arb_to_outer_floats(bhi)
    if blo_f >= bhi_f:
        return [blo.union(bhi)]
    pts = [blo_f, bhi_f]
    disc = 4 * c2 * c2 - 12 * c3 * c1
    if not (disc < arb(0)):
        sq = (disc if disc >= arb(0) else arb(0).union(disc.upper())).sqrt()
        for cp in ((-2 * c2 - sq) / (6 * c3), (-2 * c2 + sq) / (6 * c3)):
            cl, ch = _arb_to_outer_floats(cp)
            if cl > blo_f and cl < bhi_f:
                pts.append(cl)
            if ch > blo_f and ch < bhi_f:
                pts.append(ch)
    pts = sorted(set(pts))

    def _ev(bv: arb) -> tuple[arb, arb]:
        val = ((c3 * bv + c2) * bv + c1) * bv + c0
        der = (3 * c3 * bv + 2 * c2) * bv + c1
        return val, der

    cands: list[arb] = []
    for u, v in zip(pts, pts[1:]):
        if u >= v:
            continue
        vu = _ev(arb(u))[0]
        vv = _ev(arb(v))[0]
        if (vu > arb(0) and vv > arb(0)) or (vu < arb(0) and vv < arb(0)):
            if v - u <= 1e-8:
                iv = _iv_from_floats(u, v)
                if _ev(iv)[0].contains(0):
                    cands.append(iv)
            continue
        # Monotone crossing inside [u, v]: fast interval Newton + bisection
        lo_cur, hi_cur = u, v
        for _ in range(18):
            if hi_cur - lo_cur <= 1e-13:
                break
            sub = _iv_from_floats(lo_cur, hi_cur)
            val_sub, der_sub = _ev(sub)
            if not val_sub.contains(0):
                lo_cur = hi_cur + 1.0
                break
            if not der_sub.contains(0):
                mid = arb(sub.mid())
                vmid = _ev(mid)[0]
                n_iv = mid - vmid / der_sub
                if n_iv.overlaps(sub):
                    inter = sub.intersection(n_iv)
                    nl, nh = _arb_to_outer_floats(inter)
                    if nh - nl < 0.5 * (hi_cur - lo_cur):
                        lo_cur, hi_cur = max(lo_cur, nl), min(hi_cur, nh)
                        continue
            mid_f = 0.5 * (lo_cur + hi_cur)
            if not (lo_cur < mid_f < hi_cur):
                break
            vm = _ev(arb(mid_f))[0]
            vl = _ev(arb(lo_cur))[0]
            if (vl > arb(0) and vm > arb(0)) or (vl < arb(0) and vm < arb(0)):
                lo_cur = mid_f
            elif (vl < arb(0) and vm > arb(0)) or (vl > arb(0) and vm < arb(0)):
                hi_cur = mid_f
            else:
                # Uncertain sign at midpoint: keep bracketing interval safely
                break
        if lo_cur <= hi_cur:
            cands.append(_iv_from_floats(lo_cur, hi_cur))
    return cands


def _G_lower_point(S: arb, q: arb, mu: arb, v: arb, alpha: arb, z: arb, sign: int) -> tuple[arb, arb]:
    """Rigorous, fast Arb lower bound on min_b F_S(alpha, z, b) at point (alpha, z), without acb_poly.roots()."""
    if alpha < arb(1) and ((1 - alpha) * mu - abs(z)) > arb(0):
        b_star = (1 - alpha - z) * mu
        return (_arb_sq(1 - alpha) + _arb_sq(z)) * v, b_star

    codes = NEGATIVE_CODES if sign < 0 else POSITIVE_CODES
    best_lo = q / 3
    cands: list[tuple[arb, arb]] = []
    cap = abs(alpha) + abs(z) + arb(20)
    for code in codes:
        if code == "----":
            continue
        dom = _chamber_b_domain(alpha, z, code, bound_cap=cap)
        if dom is None:
            continue
        blo, bhi = dom
        fcoeffs = tuple(arb(x) for x in CHAMBER_F_B_COEFFS[code](S, alpha, z))
        dcoeffs = [arb(x) for x in CHAMBER_DFB_B_COEFFS[code](S, alpha, z)]
        for b_pt in (blo, bhi):
            if abs(b_pt) < cap:
                vb = _eval_poly_b(fcoeffs, b_pt)
                cands.append((vb, b_pt))
                if vb.lower() < best_lo.lower():
                    best_lo = vb
        while len(dcoeffs) > 1 and dcoeffs[-1].contains(0):
            if abs(float(dcoeffs[-1].mid())) > 1e-40:
                break
            dcoeffs.pop()
        if len(dcoeffs) <= 1:
            continue
        cands_b: list[arb] = []
        if code == "---+":
            # Exact factorization (b + alpha + z)^2 * ((alpha + 1)*(b + alpha + z) - 3*alpha)
            cands_b.append(-(alpha + z))
            cands_b.append(-(alpha + z) + 3 * alpha / (alpha + 1))
        elif len(dcoeffs) == 2:
            c0, c1 = dcoeffs[0], dcoeffs[1]
            if not c1.contains(0):
                cands_b.append(-c0 / c1)
        elif len(dcoeffs) == 3:
            c0, c1, c2 = dcoeffs[0], dcoeffs[1], dcoeffs[2]
            if not c2.contains(0):
                disc = c1 * c1 - 4 * c2 * c0
                if not (disc < arb(0)):
                    d_pos = disc if disc >= arb(0) else arb(0).union(disc.upper())
                    sq = d_pos.sqrt()
                    cands_b.extend([(-c1 - sq) / (2 * c2), (-c1 + sq) / (2 * c2)])
        elif len(dcoeffs) == 4:
            cands_b.extend(_solve_cubic_monotone_arb(dcoeffs, blo, bhi))

        for br in cands_b:
            if not (br < blo or br > bhi):
                vr = _eval_poly_b(fcoeffs, br)
                cands.append((vr, arb(br.mid())))
                if vr.lower() < best_lo.lower():
                    best_lo = vr
    best_b = min(cands, key=lambda item: float(item[0].mid()))[1] if cands else arb(0)
    return best_lo, best_b


def _centered_dFb_at_pt(S: arb, A_iv: arb, Z_iv: arb, b_pt: arb, sign: int) -> arb | None:
    b_iv = arb(b_pt)
    codes = _compatible_codes(A_iv, Z_iv, b_iv, sign)
    if not codes:
        return None
    # Fast direct interval evaluation first (avoids expensive Hessian evaluations)
    direct = _hull([arb(CHAMBER_GRAD[c][2](S, A_iv, Z_iv, b_iv)) for c in codes])
    if not direct.contains(0):
        return direct
    ma = arb(A_iv.mid())
    mz = arb(Z_iv.mid())
    da = A_iv - ma
    dz = Z_iv - mz
    m_codes = _compatible_codes(ma, mz, b_pt, sign)
    if not m_codes:
        return direct
    g_m = arb(CHAMBER_GRAD[m_codes[0]][2](S, ma, mz, b_pt))
    hab_h = _hull([arb(CHAMBER_HESS[c](S, A_iv, Z_iv, b_iv)[2]) for c in codes])
    hzb_h = _hull([arb(CHAMBER_HESS[c](S, A_iv, Z_iv, b_iv)[4]) for c in codes])
    centered = g_m + hab_h * da + hzb_h * dz
    return direct.intersection(centered) if direct.overlaps(centered) else direct


def _enclose_bias_neg(S: arb, A_iv: arb, T_iv: arb, b_mid: arb, mu: arb, q: arb) -> arb | None:
    """Strictly enclose b*(alpha, -t) on A_iv x (-T_iv) via B2 monotonicity + 1D Interval Newton."""
    Z_iv = -T_iv
    if A_iv < arb(1) and ((1 - A_iv) * mu - T_iv) > arb(0):
        return (1 - A_iv + T_iv) * mu

    rad = float(A_iv.rad() + T_iv.rad())
    step = max(rad * 1.5, 1e-14)
    b_iv = None
    for _ in range(12):
        blo = b_mid - step
        bhi = b_mid + step
        if blo <= -A_iv:
            step *= 0.5
            continue
        d_lo = _centered_dFb_at_pt(S, A_iv, Z_iv, blo, -1)
        d_hi = _centered_dFb_at_pt(S, A_iv, Z_iv, bhi, -1)
        if d_lo is not None and d_hi is not None and d_lo < arb(0) and d_hi > arb(0):
            b_iv = arb(blo).union(arb(bhi))
            break
        step *= 2.0
    if b_iv is None:
        return None
    codes = _compatible_codes(A_iv, Z_iv, b_iv, -1)
    if codes:
        df_mid = _centered_dFb_at_pt(S, A_iv, Z_iv, b_mid, -1)
        hbb = _hull([arb(CHAMBER_HESS[c](S, A_iv, Z_iv, b_iv)[5]) for c in codes])
        if df_mid is not None and hbb > arb(0):
            b_new = b_mid - df_mid / hbb
            if b_iv.overlaps(b_new):
                b_iv = b_iv.intersection(b_new)
    return b_iv


def _enclose_biases_pos(S: arb, A_iv: arb, T_iv: arb, mu: arb, q: arb, v: arb) -> list[arb] | None:
    """Enclose all candidate stationary/boundary optimal biases on A_iv x (+T_iv) without assuming uniqueness."""
    Z_iv = T_iv
    if A_iv < arb(1) and ((1 - A_iv) * mu - T_iv) > arb(0):
        return [(1 - A_iv - T_iv) * mu]

    s0_iv = _s0_interval(S, q, mu, A_iv)
    b_global = arb(s0_iv.lower() - T_iv.upper()).union(arb(s0_iv.upper()))
    bl_g, bh_g = _arb_to_outer_floats(b_global)
    surv: list[arb] = []
    tol = max(float(A_iv.rad() + T_iv.rad()), 1e-8)
    b_stack = [(bl_g, bh_g)]
    while b_stack:
        bl, bh = b_stack.pop()
        B_sub = _iv_from_floats(bl, bh)
        codes = _compatible_codes(A_iv, Z_iv, B_sub, 1)
        if not codes:
            continue
        d_sub = _hull([arb(CHAMBER_GRAD[c][2](S, A_iv, Z_iv, B_sub)) for c in codes])
        if not d_sub.contains(0):
            continue
        if bh - bl <= tol:
            surv.append(B_sub)
        else:
            bm = 0.5 * (bl + bh)
            if bl < bm < bh:
                b_stack.extend([(bl, bm), (bm, bh)])
            else:
                surv.append(B_sub)
        if len(b_stack) + len(surv) > 200:
            return None
    if not surv:
        return []
    surv.sort(key=lambda iv: float(iv.lower()))
    merged = [surv[0]]
    for iv in surv[1:]:
        if iv.overlaps(merged[-1]) or float(iv.lower()) <= float(merged[-1].upper()) + 1e-15:
            merged[-1] = merged[-1].union(iv)
        else:
            merged.append(iv)
    contracted: list[arb] = []
    for B_iv in merged:
        mb = arb(B_iv.mid())
        dfm = _centered_dFb_at_pt(S, A_iv, Z_iv, mb, 1)
        codes_b = _compatible_codes(A_iv, Z_iv, B_iv, 1)
        if dfm is not None and codes_b:
            hbb = _hull([arb(CHAMBER_HESS[c](S, A_iv, Z_iv, B_iv)[5]) for c in codes_b])
            if hbb > arb(0):
                b_new = mb - dfm / hbb
                if not B_iv.overlaps(b_new):
                    continue
                B_iv = B_iv.intersection(b_new)
        contracted.append(B_iv)
    return contracted


def _F_block_eval(
    S: arb,
    q: arb,
    mu: arb,
    v: arb,
    A_iv: arb,
    Z_iv: arb,
    B_iv: arb,
    ma_pt: arb,
    mz_pt: arb,
    mb_pt: arb,
    sign: int,
) -> tuple[arb, list[arb], list[list[arb]], list[str]] | None:
    """Evaluate exact value/grad AT THE POINT (ma_pt, mz_pt, mb_pt) and interval Hessian on A_iv x Z_iv x B_iv.

    IMPORTANT: ma_pt MUST be the exact image of the Taylor expansion center (e.g., (mt*mt)/mp for
    the reciprocal coordinate Q), never Q_iv.mid(), so the Taylor expansion center is consistent!
    """
    if A_iv < arb(1) and ((1 - A_iv) * mu - abs(Z_iv)) > arb(0) and B_iv >= arb(0) and (B_iv + Z_iv) >= arb(0):
        codes = ["++++"]
        Fm = arb(CHAMBER_F["++++"](S, ma_pt, mz_pt, mb_pt))
        gm = [arb(CHAMBER_GRAD["++++"][i](S, ma_pt, mz_pt, mb_pt)) for i in range(3)]
        hs = CHAMBER_HESS["++++"](S, A_iv, Z_iv, B_iv)
        H = [
            [arb(hs[0]), arb(hs[1]), arb(hs[2])],
            [arb(hs[1]), arb(hs[3]), arb(hs[4])],
            [arb(hs[2]), arb(hs[4]), arb(hs[5])],
        ]
        return Fm, gm, H, codes

    codes = _compatible_codes(A_iv, Z_iv, B_iv, sign)
    if not codes:
        return None
    m_codes = _compatible_codes(ma_pt, mz_pt, mb_pt, sign)
    if not m_codes:
        # Point (ma_pt, mz_pt, mb_pt) lies just outside due to Arb rounding of mq; fallback to compatible codes
        m_codes = codes
    mc = m_codes[0]
    Fm = arb(CHAMBER_F[mc](S, ma_pt, mz_pt, mb_pt))
    gm = [arb(CHAMBER_GRAD[mc][i](S, ma_pt, mz_pt, mb_pt)) for i in range(3)]
    H = [[arb(0)] * 3 for _ in range(3)]
    hs_list = [CHAMBER_HESS[c](S, A_iv, Z_iv, B_iv) for c in codes]
    idxs = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    for k, (i, j) in enumerate(idxs):
        val = _hull([arb(hs[k]) for hs in hs_list])
        H[i][j] = H[j][i] = val
    return Fm, gm, H, codes


def _interval_ldlt_pd(HL: list[list[arb]]) -> bool:
    """Strictly verify positive definiteness of every matrix in interval 4x4 Hessian HL via interval LDL^T."""
    L = [[arb(0)] * 4 for _ in range(4)]
    pivots: list[arb] = []
    for i in range(4):
        piv = HL[i][i]
        for k in range(i):
            piv = piv - L[i][k] * L[i][k] * pivots[k]
        if not (piv > arb(0)):
            return False
        pivots.append(piv)
        L[i][i] = arb(1)
        for j in range(i + 1, 4):
            entry = HL[j][i]
            for k in range(i):
                entry = entry - L[j][k] * L[i][k] * pivots[k]
            L[j][i] = entry / piv
    return True


def _eval_L_taylor(
    S: arb,
    q: arb,
    mu: arb,
    v: arb,
    I_v: arb,
    lam_v: arb,
    T_iv: arb,
    P_iv: arb,
    B1_iv: arb,
    B2_iv: arb,
    sign: int,
    swap_coords: bool,
) -> dict | None:
    """Evaluate 2nd-order Taylor L(t, p, b1, b2) around exact center (mt, mp, mb1, mb2)."""
    mt = arb(T_iv.mid())
    mp = arb(P_iv.mid())
    mb1 = arb(B1_iv.mid())
    mb2 = arb(B2_iv.mid())
    Q_iv = (T_iv * T_iv) / P_iv
    mq = (mt * mt) / mp
    Z_iv = sign * T_iv
    mz = sign * mt

    if not swap_coords:
        A_iv, C_iv = P_iv, Q_iv
        ma_pt, mc_pt = mp, mq
    else:
        C_iv, A_iv = P_iv, Q_iv
        mc_pt, ma_pt = mp, mq

    blk1 = _F_block_eval(S, q, mu, v, A_iv, Z_iv, B1_iv, ma_pt, mz, mb1, sign)
    blk2 = _F_block_eval(S, q, mu, v, C_iv, Z_iv, B2_iv, mc_pt, mz, mb2, sign)
    if blk1 is None or blk2 is None:
        return None
    F1m, g1m, H1, c1s = blk1
    F2m, g2m, H2, c2s = blk2

    Lm = F1m + I_v * F2m + 2 * lam_v * mt * mt

    qt = 2 * T_iv / P_iv
    qp = -(T_iv * T_iv) / (P_iv * P_iv)
    qtt = 2 / P_iv
    qtp = -2 * T_iv / (P_iv * P_iv)
    qpp = 2 * (T_iv * T_iv) / (P_iv**3)
    qtm = 2 * mt / mp
    qpm = -(mt * mt) / (mp * mp)

    if not swap_coords:
        g_q_iv = (
            _hull([arb(CHAMBER_GRAD[c][0](S, C_iv, Z_iv, B2_iv)) for c in c2s])
            if c2s != ["++++"]
            else (2 * (C_iv - 1) * v + 2 * mu * (B2_iv - (1 - C_iv - Z_iv) * mu))
        )
        gm = [
            sign * g1m[1] + I_v * (qtm * g2m[0] + sign * g2m[1]) + 4 * lam_v * mt,
            g1m[0] + I_v * (qpm * g2m[0]),
            g1m[2],
            I_v * g2m[2],
        ]
        HL = [[arb(0)] * 4 for _ in range(4)]
        HL[0][0] = H1[1][1] + I_v * (qt * qt * H2[0][0] + 2 * sign * qt * H2[0][1] + H2[1][1] + qtt * g_q_iv) + 4 * lam_v
        HL[0][1] = HL[1][0] = sign * H1[0][1] + I_v * (qt * qp * H2[0][0] + sign * qp * H2[0][1] + qtp * g_q_iv)
        HL[0][2] = HL[2][0] = sign * H1[1][2]
        HL[0][3] = HL[3][0] = I_v * (qt * H2[0][2] + sign * H2[1][2])
        HL[1][1] = H1[0][0] + I_v * (qp * qp * H2[0][0] + qpp * g_q_iv)
        HL[1][2] = HL[2][1] = H1[0][2]
        HL[1][3] = HL[3][1] = I_v * qp * H2[0][2]
        HL[2][2] = H1[2][2]
        HL[3][3] = I_v * H2[2][2]
    else:
        g_q_iv = (
            _hull([arb(CHAMBER_GRAD[c][0](S, A_iv, Z_iv, B1_iv)) for c in c1s])
            if c1s != ["++++"]
            else (2 * (A_iv - 1) * v + 2 * mu * (B1_iv - (1 - A_iv - Z_iv) * mu))
        )
        gm = [
            qtm * g1m[0] + sign * g1m[1] + I_v * (sign * g2m[1]) + 4 * lam_v * mt,
            qpm * g1m[0] + I_v * g2m[0],
            g1m[2],
            I_v * g2m[2],
        ]
        HL = [[arb(0)] * 4 for _ in range(4)]
        HL[0][0] = (qt * qt * H1[0][0] + 2 * sign * qt * H1[0][1] + H1[1][1] + qtt * g_q_iv) + I_v * H2[1][1] + 4 * lam_v
        HL[0][1] = HL[1][0] = (qt * qp * H1[0][0] + sign * qp * H1[0][1] + qtp * g_q_iv) + I_v * (sign * H2[0][1])
        HL[0][2] = HL[2][0] = qt * H1[0][2] + sign * H1[1][2]
        HL[0][3] = HL[3][0] = I_v * sign * H2[1][2]
        HL[1][1] = (qp * qp * H1[0][0] + qpp * g_q_iv) + I_v * H2[0][0]
        HL[1][2] = HL[2][1] = qp * H1[0][2]
        HL[1][3] = HL[3][1] = I_v * H2[0][2]
        HL[2][2] = H1[2][2]
        HL[3][3] = I_v * H2[2][2]

    dx = [T_iv - mt, P_iv - mp, B1_iv - mb1, B2_iv - mb2]
    grad_iv = [gm[i] + sum(HL[i][j] * dx[j] for j in range(4)) for i in range(4)]
    quad = arb(0)
    for i in range(4):
        quad += (arb(1) / 2) * HL[i][i] * _arb_sq(dx[i])
        for j in range(i + 1, 4):
            quad += HL[i][j] * dx[i] * dx[j]
    L_iv = Lm + sum(gm[i] * dx[i] for i in range(4)) + quad
    return {"L_iv": L_iv, "grad_iv": grad_iv, "gm": gm, "HL": HL, "c1s": c1s, "c2s": c2s}


def _try_krawczyk_box(
    S: arb,
    q: arb,
    mu: arb,
    v: arb,
    I_v: arb,
    lam_v: arb,
    T_iv: arb,
    P_iv: arb,
    B1_iv: arb,
    B2_iv: arb,
    sign: int,
    swap_coords: bool,
    contract_steps: int = 5,
) -> dict | None:
    out = _eval_L_taylor(S, q, mu, v, I_v, lam_v, T_iv, P_iv, B1_iv, B2_iv, sign, swap_coords)
    if out is None or len(out["c1s"]) != 1 or len(out["c2s"]) != 1:
        return None
    HL = out["HL"]
    gm = out["gm"]
    if not _interval_ldlt_pd(HL):
        return None
    Hm = arb_mat(4, 4, [arb(HL[i][j].mid()) for i in range(4) for j in range(4)])
    try:
        Y = Hm.inv()
    except Exception:
        return None
    xs = [T_iv, P_iv, B1_iv, B2_iv]
    ms = [arb(x.mid()) for x in xs]
    dx = [x - m for x, m in zip(xs, ms)]
    kbox = []
    for i in range(4):
        shift = sum(Y[i, j] * gm[j] for j in range(4))
        rem = arb(0)
        for j in range(4):
            entry = (arb(1) if i == j else arb(0)) - sum(Y[i, k] * HL[k][j] for k in range(4))
            rem += entry * dx[j]
        ki = ms[i] - shift + rem
        if not (ki.lower() > xs[i].lower() and ki.upper() < xs[i].upper()):
            return None
        kbox.append(ki)

    for _ in range(contract_steps):
        out2 = _eval_L_taylor(S, q, mu, v, I_v, lam_v, kbox[0], kbox[1], kbox[2], kbox[3], sign, swap_coords)
        if out2 is None or len(out2["c1s"]) != 1 or len(out2["c2s"]) != 1:
            break
        HL2, gm2 = out2["HL"], out2["gm"]
        try:
            Y2 = arb_mat(4, 4, [arb(HL2[i][j].mid()) for i in range(4) for j in range(4)]).inv()
        except Exception:
            break
        ms2 = [arb(x.mid()) for x in kbox]
        dx2 = [x - m for x, m in zip(kbox, ms2)]
        knew = []
        valid = True
        for i in range(4):
            shift = sum(Y2[i, j] * gm2[j] for j in range(4))
            rem = sum(((arb(1) if i == j else arb(0)) - sum(Y2[i, k] * HL2[k][j] for k in range(4))) * dx2[j] for j in range(4))
            ki = ms2[i] - shift + rem
            if not kbox[i].overlaps(ki):
                valid = False
                break
            knew.append(kbox[i].intersection(ki))
        if not valid:
            break
        kbox = knew

    final_eval = _eval_L_taylor(S, q, mu, v, I_v, lam_v, kbox[0], kbox[1], kbox[2], kbox[3], sign, swap_coords)
    return {
        "kbox": kbox,
        "outer_box": [T_iv, P_iv, B1_iv, B2_iv],
        "L_iv": final_eval["L_iv"] if final_eval else out["L_iv"],
        "sign": sign,
        "c1": out["c1s"][0],
        "c2": out["c2s"][0],
        "swap_coords": swap_coords,
    }


def _refine_krawczyk_loss(
    env: ExactAlgebraicEnv,
    outer_box: list[arb],
    sign: int,
    swap_coords: bool,
    dps: int,
) -> arb:
    """Re-run Krawczyk starting from outer_box at elevated Arb precision dps."""
    flint.ctx.dps = max(flint.ctx.dps, dps)
    S, I_v, lam_v = env.params_arb(dps)
    q = 1 - S
    mu = q / 2
    v = q / 3 - q * q / 4
    box_d = [rat_interval_to_arb(*arb_to_rat_bounds(x), dps=dps) for x in outer_box]
    kr = _try_krawczyk_box(S, q, mu, v, I_v, lam_v, box_d[0], box_d[1], box_d[2], box_d[3], sign, swap_coords, contract_steps=8)
    if kr is None:
        raise UnresolvedAlgebraicComparison("Krawczyk refinement failed at elevated precision")
    return kr["L_iv"]


def _solve_sector(
    S: arb,
    q: arb,
    mu: arb,
    v: arb,
    I_v: arb,
    lam_v: arb,
    J_ub: arb,
    t_lo: float,
    t_hi: float,
    p_hi: float,
    sign: int,
    swap_coords: bool,
    coarse_w: float = 0.015,
    min_w: float = 1e-8,
    max_iters: int = 120000,
) -> dict:
    """Solve one triangle sector (either a >= c via (t, a) or c >= a via (t, c))."""
    def _minkowski_lb(T_iv: arb, P_iv: arb, tlo: float) -> arb:
        Q_iv = (T_iv * T_iv) / P_iv
        A_iv_l, C_iv_l = (P_iv, Q_iv) if not swap_coords else (Q_iv, P_iv)
        a_int = A_iv_l < arb(1) and ((1 - A_iv_l) * mu - T_iv) > arb(0)
        c_int = C_iv_l < arb(1) and ((1 - C_iv_l) * mu - T_iv) > arb(0)
        if a_int and c_int:
            t_sq = _arb_sq(T_iv)
            lb1 = (_arb_sq(1 - A_iv_l) + t_sq) * v
            lb2 = (_arb_sq(1 - C_iv_l) + t_sq) * v
            return lb1 + I_v * lb2 + 2 * lam_v * arb(tlo) * arb(tlo)
        mt = arb(T_iv.mid())
        mp = arb(P_iv.mid())
        mq = (mt * mt) / mp
        rp = arb(P_iv.rad())
        rt = arb(T_iv.rad())
        rq = arb(abs(Q_iv - mq).upper())
        mz = sign * mt
        if a_int:
            lb1 = (_arb_sq(1 - A_iv_l) + _arb_sq(T_iv)) * v
        else:
            ma_pt = mp if not swap_coords else mq
            da = rp if not swap_coords else rq
            g1, _ = _G_lower_point(S, q, mu, v, ma_pt, mz, sign)
            d1 = (q / 3 * (da * da + rt * rt) + q * q / 2 * da * rt).sqrt()
            s1 = g1.sqrt() - d1
            lb1 = s1 * s1 if s1 > arb(0) else arb(0)
        if c_int:
            lb2 = (_arb_sq(1 - C_iv_l) + _arb_sq(T_iv)) * v
        else:
            mc_pt = mq if not swap_coords else mp
            dc = rq if not swap_coords else rp
            g2, _ = _G_lower_point(S, q, mu, v, mc_pt, mz, sign)
            d2 = (q / 3 * (dc * dc + rt * rt) + q * q / 2 * dc * rt).sqrt()
            s2 = g2.sqrt() - d2
            lb2 = s2 * s2 if s2 > arb(0) else arb(0)
        return lb1 + I_v * lb2 + 2 * lam_v * arb(tlo) * arb(tlo)

    stack = [(t_lo, t_hi, t_lo, p_hi)]
    stage1_boxes = []
    pruned_lb = iters = 0
    while stack and iters < max_iters:
        tlo, thi, plo, phi = stack.pop()
        iters += 1
        if phi < tlo:
            pruned_lb += 1
            continue
        T_iv = _iv_from_floats(tlo, thi)
        P_iv = _iv_from_floats(plo, phi)
        lb = _minkowski_lb(T_iv, P_iv, tlo)
        # Strict pruning lb > J_ub preserves coexistence ties lb == J_ub!
        if lb > J_ub:
            pruned_lb += 1
            continue
        if max(thi - tlo, phi - plo) <= coarse_w:
            stage1_boxes.append((tlo, thi, plo, phi))
        else:
            if thi - tlo >= phi - plo:
                tm = 0.5 * (tlo + thi)
                if tlo < tm < thi:
                    stack.extend([(tlo, tm, plo, phi), (tm, thi, plo, phi)])
                else:
                    stage1_boxes.append((tlo, thi, plo, phi))
            else:
                pm = 0.5 * (plo + phi)
                if plo < pm < phi:
                    stack.extend([(tlo, thi, plo, pm), (tlo, thi, pm, phi)])
                else:
                    stage1_boxes.append((tlo, thi, plo, phi))

    if stack:
        return {"status": "UNRESOLVED", "reason": "Stage 1 iteration budget exceeded", "iters": iters}

    p_val = p_grad = it2 = 0
    unique_roots: list[dict] = []
    unresolved_boxes: list[tuple[arb, arb, arb, arb]] = []
    stk2 = stage1_boxes[:]
    while stk2 and it2 < max_iters:
        tlo, thi, plo, phi = stk2.pop()
        it2 += 1
        if phi < tlo:
            continue
        T_iv = _iv_from_floats(tlo, thi)
        P_iv = _iv_from_floats(plo, phi)
        covered = False
        for ur in unique_roots:
            oT, oP = ur["outer_box"][0], ur["outer_box"][1]
            if oT.contains(T_iv) and oP.contains(P_iv):
                covered = True
                break
        if covered:
            continue

        # Fast Minkowski check before expensive bias enclosure & Hessian Taylor
        if max(thi - tlo, phi - plo) >= 1e-4 and _minkowski_lb(T_iv, P_iv, tlo) > J_ub:
            p_val += 1
            continue

        Q_iv = (T_iv * T_iv) / P_iv
        A_iv, C_iv = (P_iv, Q_iv) if not swap_coords else (Q_iv, P_iv)
        mt = arb(T_iv.mid())
        mp = arb(P_iv.mid())
        mq = (mt * mt) / mp
        ma, mc = (mp, mq) if not swap_coords else (mq, mp)

        if sign == -1:
            _, b1_mid = _G_lower_point(S, q, mu, v, ma, -mt, -1)
            _, b2_mid = _G_lower_point(S, q, mu, v, mc, -mt, -1)
            b1_iv = _enclose_bias_neg(S, A_iv, T_iv, b1_mid, mu, q)
            b2_iv = _enclose_bias_neg(S, C_iv, T_iv, b2_mid, mu, q)
            bias_pairs = [(b1_iv, b2_iv)] if (b1_iv is not None and b2_iv is not None) else None
        else:
            b1_list = _enclose_biases_pos(S, A_iv, T_iv, mu, q, v)
            b2_list = _enclose_biases_pos(S, C_iv, T_iv, mu, q, v)
            bias_pairs = [(b1, b2) for b1 in b1_list for b2 in b2_list] if (b1_list is not None and b2_list is not None) else None

        can_prune_all = False
        all_branches_resolved = False
        if bias_pairs is not None:
            surviving_pairs = []
            for b1_iv, b2_iv in bias_pairs:
                res = _eval_L_taylor(S, q, mu, v, I_v, lam_v, T_iv, P_iv, b1_iv, b2_iv, sign, swap_coords)
                if res is None:
                    continue
                if res["L_iv"] > J_ub:
                    p_val += 1
                    continue
                if not all(g.contains(0) for g in res["grad_iv"]):
                    p_grad += 1
                    continue
                surviving_pairs.append((b1_iv, b2_iv, res))
            if not surviving_pairs:
                can_prune_all = True
            else:
                all_resolved = True
                new_roots = []
                for b1_iv, b2_iv, _ in surviving_pairs:
                    kr = _try_krawczyk_box(S, q, mu, v, I_v, lam_v, T_iv, P_iv, b1_iv, b2_iv, sign, swap_coords)
                    if kr is None and max(thi - tlo, phi - plo) <= 1e-3:
                        rad_t = max(float(T_iv.rad()) * 1.8, 1e-9)
                        rad_p = max(float(P_iv.rad()) * 1.8, 1e-9)
                        t_ext_lo = max(t_lo * 0.5, float(mt) - rad_t)
                        p_ext_lo = max(t_lo * 0.5, float(mp) - rad_p)
                        T_ext = _iv_from_floats(t_ext_lo, float(mt) + rad_t)
                        P_ext = _iv_from_floats(p_ext_lo, float(mp) + rad_p)
                        Q_ext = (T_ext * T_ext) / P_ext
                        A_ext, C_ext = (P_ext, Q_ext) if not swap_coords else (Q_ext, P_ext)
                        if sign == -1:
                            b1e = _enclose_bias_neg(S, A_ext, T_ext, b1_mid, mu, q)
                            b2e = _enclose_bias_neg(S, C_ext, T_ext, b2_mid, mu, q)
                            if b1e is not None and b2e is not None:
                                kr = _try_krawczyk_box(S, q, mu, v, I_v, lam_v, T_ext, P_ext, b1e, b2e, sign, swap_coords)
                    if kr is None:
                        all_resolved = False
                        break
                    new_roots.append(kr)
                if all_resolved:
                    unique_roots.extend(new_roots)
                    all_branches_resolved = True

        if can_prune_all or all_branches_resolved:
            continue

        if max(thi - tlo, phi - plo) <= min_w:
            if bias_pairs:
                for b1_iv, b2_iv in bias_pairs:
                    unresolved_boxes.append((T_iv, P_iv, b1_iv, b2_iv))
            else:
                b_wide = _iv_from_floats(-p_hi - t_hi - 5.0, float(mu.upper()) + t_hi + 2.0)
                unresolved_boxes.append((T_iv, P_iv, b_wide, b_wide))
        else:
            if thi - tlo >= phi - plo:
                tm = 0.5 * (tlo + thi)
                if tlo < tm < thi:
                    stk2.extend([(tlo, tm, plo, phi), (tm, thi, plo, phi)])
                else:
                    b_wide = _iv_from_floats(-p_hi - t_hi - 5.0, float(mu.upper()) + t_hi + 2.0)
                    unresolved_boxes.append((T_iv, P_iv, b_wide, b_wide))
            else:
                pm = 0.5 * (plo + phi)
                if plo < pm < phi:
                    stk2.extend([(tlo, thi, plo, pm), (tlo, thi, pm, phi)])
                else:
                    b_wide = _iv_from_floats(-p_hi - t_hi - 5.0, float(mu.upper()) + t_hi + 2.0)
                    unresolved_boxes.append((T_iv, P_iv, b_wide, b_wide))

    if stk2:
        return {"status": "UNRESOLVED", "reason": "Stage 2 iteration budget exceeded", "iters": it2}
    return {
        "status": "CERTIFIED_SECTOR" if not unresolved_boxes else "NEEDS_ALGEBRAIC_FALLBACK",
        "stage1_pruned": pruned_lb,
        "stage1_kept": len(stage1_boxes),
        "stage2_iters": it2,
        "pruned_val": p_val,
        "pruned_grad": p_grad,
        "unique_roots": unique_roots,
        "unresolved_boxes": unresolved_boxes,
    }


def _cluster_boxes(boxes: list[tuple[arb, arb, arb, arb]]) -> list[list[arb]]:
    """Group overlapping or adjacent unresolved boxes into connected bounding boxes."""
    clusters: list[list[arb]] = []
    for box in boxes:
        merged = False
        for c in clusters:
            if all(a.overlaps(b) for a, b in zip(box, c)):
                for i in range(4):
                    c[i] = c[i].union(box[i])
                merged = True
                break
        if not merged:
            clusters.append(list(box))
    # Iterative closure merge
    changed = True
    while changed:
        changed = False
        new_c: list[list[arb]] = []
        for c in clusters:
            merged = False
            for nc in new_c:
                if all(a.overlaps(b) for a, b in zip(c, nc)):
                    for i in range(4):
                        nc[i] = nc[i].union(c[i])
                    merged = True
                    changed = True
                    break
            if not merged:
                new_c.append(c)
        clusters = new_c
    return clusters


def _deduplicate_candidates(cands: list[dict]) -> list[dict]:
    """Deduplicate roots across overlapping Krawczyk boxes, chamber interfaces, and seam a=c."""
    unique: list[dict] = []
    for c in cands:
        dup = False
        for u in unique:
            if c.get("kind") == "POSITIVE_DIMENSIONAL_COMPONENT" or u.get("kind") == "POSITIVE_DIMENSIONAL_COMPONENT":
                if (
                    c.get("kind") == u.get("kind")
                    and c["sign"] == u["sign"]
                    and c["chambers"] == u["chambers"]
                    and c.get("curve_equation") == u.get("curve_equation")
                ):
                    dup = True
                    break
                continue
            # Compare in physical (sign, a, t, b1, b2) space so swap_coords=False/True along a=c AND adjacent interfaces merge!
            if (
                c["sign"] == u["sign"]
                and c["a_iv"].overlaps(u["a_iv"])
                and c["t_iv"].overlaps(u["t_iv"])
                and c["b1_iv"].overlaps(u["b1_iv"])
                and c["b2_iv"].overlaps(u["b2_iv"])
            ):
                u["a_iv"] = u["a_iv"].intersection(c["a_iv"])
                u["t_iv"] = u["t_iv"].intersection(c["t_iv"])
                u["b1_iv"] = u["b1_iv"].intersection(c["b1_iv"])
                u["b2_iv"] = u["b2_iv"].intersection(c["b2_iv"])
                u["L_iv"] = u["L_iv"].intersection(c["L_iv"])
                if c["chambers"] not in u["chamber_interfaces"]:
                    u["chamber_interfaces"].append(c["chambers"])
                dup = True
                break
        if not dup:
            c["chamber_interfaces"] = [c["chambers"]]
            unique.append(c)
    return unique


def _axis_minimizers_list(I_cmp_1: int, mu_iv: arb, mu_expr: sp.Expr) -> list[dict]:
    out = []
    if I_cmp_1 <= 0:
        for sgn in (1, -1):
            out.append({
                "type": "AXIS",
                "w1": str(sgn),
                "w2": "0",
                "b1": "0",
                "b2": str(mu_expr),
                "b2_interval": str(mu_iv),
            })
    if I_cmp_1 >= 0:
        for sgn in (1, -1):
            out.append({
                "type": "AXIS",
                "w1": "0",
                "w2": str(sgn),
                "b1": str(mu_expr),
                "b1_interval": str(mu_iv),
                "b2": "0",
            })
    return out


def _expand_minimizer_orbits(cand: dict, I_cmp_1: int) -> list[dict]:
    """Expand discrete sign-flip (w1, w2) -> (-w1, -w2) and I=1 feature swap (w1, b1) <-> (w2, b2)."""
    if cand.get("kind") == "POSITIVE_DIMENSIONAL_COMPONENT":
        return [{
            "type": "POSITIVE_DIMENSIONAL_COMPONENT",
            "sign": cand["sign"],
            "chambers": cand["chambers"],
            "curve_equation": cand["curve_equation"],
            "sample_t": cand["sample_t"],
            "sample_a_interval": cand["sample_a_interval"],
            "L_interval": str(cand["L_iv"]),
            "symmetries": "Includes simultaneous sign reversal (w1, w2) -> (-w1, -w2)"
            + (" and feature swap (w1, b1) <-> (w2, b2)" if I_cmp_1 == 0 else ""),
        }]

    a_iv, c_iv, t_iv = cand["a_iv"], cand["c_iv"], cand["t_iv"]
    b1_iv, b2_iv = cand["b1_iv"], cand["b2_iv"]
    w1_iv = a_iv.sqrt()
    w2_iv = cand["sign"] * c_iv.sqrt()
    configs = []
    for flip in (1, -1):
        configs.append({
            "type": "NON_AXIS_POINT",
            "sign": cand["sign"],
            "chambers": cand["chambers"],
            "chamber_interfaces": cand.get("chamber_interfaces", [cand["chambers"]]),
            "symmetric": cand.get("symmetric", False),
            "L_interval": str(cand["L_iv"]),
            "a_interval": str(a_iv),
            "c_interval": str(c_iv),
            "t_interval": str(t_iv),
            "w1_interval": str(flip * w1_iv),
            "w2_interval": str(flip * w2_iv),
            "b1_interval": str(b1_iv),
            "b2_interval": str(b2_iv),
            "algebraic_certificate": cand.get("algebraic_certificate", {}),
        })
    if I_cmp_1 == 0 and not cand.get("symmetric", False):
        # Also include swapped (w2, w1, b2, b1) partners!
        for flip in (1, -1):
            configs.append({
                "type": "NON_AXIS_POINT",
                "sign": cand["sign"],
                "chambers": (cand["chambers"][1], cand["chambers"][0]),
                "chamber_interfaces": [(c[1], c[0]) for c in cand.get("chamber_interfaces", [cand["chambers"]])],
                "symmetric": False,
                "swap_partner_of_primary": True,
                "L_interval": str(cand["L_iv"]),
                "a_interval": str(c_iv),
                "c_interval": str(a_iv),
                "t_interval": str(t_iv),
                "w1_interval": str(flip * w2_iv),
                "w2_interval": str(flip * w1_iv),
                "b1_interval": str(b2_iv),
                "b2_interval": str(b1_iv),
                "algebraic_certificate": cand.get("algebraic_certificate", {}),
            })
    return configs


def _transform_swap_duality_result(sub: dict, orig_env: ExactAlgebraicEnv, dps: int) -> dict:
    """Transform normalized I' = 1/I < 1 certificate back to original I > 1 via exact swap duality."""
    flint.ctx.dps = max(flint.ctx.dps, dps)
    I_orig_iv = orig_env.to_arb(orig_env.I, dps)
    S_iv = orig_env.to_arb(orig_env.S, dps)
    mu_expr = (1 - orig_env.S) / 2
    mu_iv = (1 - S_iv) / 2

    def _scale_iv_str(s: str) -> str:
        val = arb(s) * I_orig_iv if "+/-" in s else orig_env.to_arb(sp.sympify(s), dps) * I_orig_iv
        return str(val)

    res = dict(sub)
    res["swapped_via_duality"] = True
    res["params"] = {"S": str(orig_env.S), "I": str(orig_env.I), "lam": str(orig_env.lam)}
    res["objective_scale_factor"] = str(orig_env.I)
    v_expr = (1 - orig_env.S) / 3 - ((1 - orig_env.S) / 2) ** 2
    res["axis_value"] = str(sp.cancel(v_expr))
    res["axis_interval"] = str((1 - S_iv) / 3 - ((1 - S_iv) / 2) ** 2)

    if "global_min_L_interval" in res:
        res["global_min_L_interval"] = str(arb(res["global_min_L_interval"]) * I_orig_iv)

    swapped_mins = []
    for m in res.get("global_minimizers", []):
        if m["type"] == "AXIS":
            swapped_mins.append({
                "type": "AXIS",
                "w1": m["w2"],
                "w2": m["w1"],
                "b1": m["b2"],
                "b2": m["b1"],
                "b1_interval": str(mu_iv),
            })
        elif m["type"] == "NON_AXIS_POINT":
            swapped_mins.append({
                **m,
                "chambers": (m["chambers"][1], m["chambers"][0]),
                "chamber_interfaces": [(c[1], c[0]) for c in m.get("chamber_interfaces", [m["chambers"]])],
                "L_interval": str(arb(m["L_interval"]) * I_orig_iv),
                "a_interval": m["c_interval"],
                "c_interval": m["a_interval"],
                "w1_interval": m["w2_interval"],
                "w2_interval": m["w1_interval"],
                "b1_interval": m["b2_interval"],
                "b2_interval": m["b1_interval"],
            })
        else:
            swapped_mins.append({
                **m,
                "chambers": (m["chambers"][1], m["chambers"][0]),
                "L_interval": str(arb(m["L_interval"]) * I_orig_iv),
                "swapped_coordinates": True,
            })
    res["global_minimizers"] = swapped_mins
    if "winner" in res and isinstance(res["winner"], dict):
        w = res["winner"]
        res["winner"] = {
            **w,
            "chambers": (w["chambers"][1], w["chambers"][0]),
            "L_interval": str(arb(w["L_interval"]) * I_orig_iv),
            "a_interval": w["c_interval"],
            "c_interval": w["a_interval"],
            "w1_interval": w["w2_interval"],
            "w2_interval": w["w1_interval"],
            "b1_interval": w["b2_interval"],
            "b2_interval": w["b1_interval"],
        }
    return res


def solve_certified(
    S_in,
    I_in,
    lam_in,
    seed_witness: tuple | None = None,
    dps: int = 60,
    prune_with_witness: bool = True,
) -> dict:
    """Exhaustively certify global minimizers for exact rational or algebraic (S, I, lam).

    Distinguishes all 5 Task 2.4 outcomes:
    - AXIS_ONLY_OPTIMAL
    - NON_AXIS_OPTIMAL
    - AXIS_NON_AXIS_COEXISTENCE
    - MULTI_PHASE_NON_AXIS_COEXISTENCE
    - UNRESOLVED
    """
    t_start = time.monotonic()
    flint.ctx.dps = dps
    env = ExactAlgebraicEnv.from_inputs(S_in, I_in, lam_in)

    I_cmp_1 = env.exact_sign(env.I - 1)
    if I_cmp_1 > 0:
        sub = solve_certified(
            env.S,
            sp.cancel(1 / env.I),
            sp.cancel(env.lam / env.I),
            seed_witness=None,
            dps=dps,
            prune_with_witness=prune_with_witness,
        )
        return _transform_swap_duality_result(sub, env, dps)

    S, I_v, lam_v = env.params_arb(dps)
    q = 1 - S
    mu = q / 2
    v = q / 3 - q * q / 4
    A_axis_arb = I_v * v

    q_e = 1 - env.S
    mu_e = q_e / 2
    v_e = q_e / 3 - q_e**2 / 4
    A_axis_expr = sp.cancel(env.I * v_e)
    A_axis_spec = AlgebraicValueSpec(kind="expr", expr=A_axis_expr)

    # 1. Theorem T11: lambda >= min(1, I) * v => AXIS_ONLY_OPTIMAL immediately
    if env.exact_sign(env.lam - A_axis_expr) >= 0:
        return {
            "status": "AXIS_ONLY_OPTIMAL",
            "certified": True,
            "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
            "axis_value": str(A_axis_expr),
            "axis_interval": str(A_axis_arb),
            "global_min_L_interval": str(A_axis_arb),
            "proof_route": "Theorem T11 (lambda >= min(1, I)*v strictly excludes all non-axis points)",
            "global_minimizers": _axis_minimizers_list(I_cmp_1, mu, mu_e),
            "elapsed_seconds": time.monotonic() - t_start,
        }

    # 2. Local bifurcation check + witness upper bound
    local = _local_bifurcation_quantities(env)
    lam_cmp_loc = env.exact_sign(env.lam - local["lam_loc"])
    J_ub_expr = A_axis_expr
    J_ub_spec = A_axis_spec
    witness_info = None

    if seed_witness is not None:
        wr = tuple(sp.sympify(x) for x in seed_witness)
        w_val = exact_L_rational(env.S, env.I, env.lam, *wr)
        if env.exact_sign(w_val - A_axis_expr) < 0:
            J_ub_expr = w_val
            J_ub_spec = AlgebraicValueSpec(kind="expr", expr=w_val)
            witness_info = {"weights_and_biases": [str(x) for x in wr], "loss": str(w_val)}

    if prune_with_witness and witness_info is None:
        J_ub_expr, J_ub_spec, witness_info = _find_exact_witness_upper_bound(env, A_axis_expr, A_axis_arb)

    # If still no witness beating axis AND locally unstable (lam < lam_loc* or lam == lam_loc* & c3 < 0), build local witness
    if witness_info is None and (lam_cmp_loc < 0 or (lam_cmp_loc == 0 and env.exact_sign(local["c3_star"]) < 0)):
        loc_w = _generate_local_witness(env, A_axis_expr, local)
        if loc_w is not None:
            J_ub_expr, J_ub_spec, witness_info = loc_w

    J_ub = J_ub_spec.to_arb(env, dps=dps)
    J_ub_lt_axis = env.exact_sign(J_ub_expr - A_axis_expr) < 0

    # 3. Compact bounds B1
    rho_a = (3 * J_ub / q).sqrt()
    rho_c = (3 * J_ub / (I_v * q)).sqrt()
    if not (rho_c < arb(1)):
        return {"status": "UNRESOLVED", "certified": False, "reason": "rho_c >= 1"}
    _, Ua = _arb_to_outer_floats((1 + rho_a) / (1 - rho_a))
    _, Uc = _arb_to_outer_floats((1 + rho_c) / (1 - rho_c))
    _, T_max = _arb_to_outer_floats((J_ub / (2 * lam_v)).sqrt())

    # 4. Rigorous t_cut > 0 (Minkowski if J_ub < A_axis, else small-t tail handler)
    if J_ub_lt_axis:
        t_cut = float(((v.sqrt() - (J_ub / I_v).sqrt()) / (v.sqrt() + (q / 3).sqrt())).lower()) * 0.98
        if t_cut <= 0.0:
            return {"status": "UNRESOLVED", "certified": False, "reason": "Minkowski t_cut <= 0 despite J_ub < axis"}
        while t_cut > 0.0:
            tc = arb(t_cut)
            margin = (1 - tc) * v.sqrt() - tc * (q / 3).sqrt()
            if margin > arb(0) and (I_v * margin * margin) > J_ub:
                break
            t_cut *= 0.9
        t_cut_route = "Minkowski lower bound (J_ub < axis)"
    else:
        t_tail = _certify_small_t_tail(env, local, lam_cmp_loc, dps=dps)
        if t_tail is None or t_tail <= 0.0:
            return {
                "status": "UNRESOLVED",
                "certified": False,
                "reason": "Could not certify positive small-t tail cutoff at J_ub == axis",
                "axis_value": str(A_axis_expr),
            }
        t_cut = t_tail
        t_cut_route = "Rescaled small-t blow-up tail certification (L > axis on 0 < t <= t_tail)"

    # 5. Sector search on t in [t_cut, T_max] at compact sector_dps=40
    sectors = [(1, False, Ua), (-1, False, Ua)]
    if I_cmp_1 < 0:
        sectors.extend([(1, True, Uc), (-1, True, Uc)])

    sector_reports = []
    candidates: list[dict] = []

    _prev_dps = flint.ctx.dps
    sector_dps = min(dps, 40)
    flint.ctx.dps = sector_dps
    try:
        S_sec, I_sec, lam_sec = env.params_arb(sector_dps)
        q_sec = 1 - S_sec
        mu_sec = q_sec / 2
        v_sec = q_sec / 3 - q_sec * q_sec / 4
        J_ub_sec = J_ub_spec.to_arb(env, dps=sector_dps)

        for sgn, swp, p_hi in sectors:
            t_hi = min(T_max, p_hi)
            if t_hi <= t_cut:
                sector_reports.append({"sign": sgn, "swap_coords": swp, "status": "PRUNED_BOUNDS"})
                continue
            rep = _solve_sector(S_sec, q_sec, mu_sec, v_sec, I_sec, lam_sec, J_ub_sec, t_cut, t_hi, p_hi, sgn, swp)
            sector_reports.append({
                "sign": sgn,
                "swap_coords": swp,
                "status": rep["status"],
                **{k: val for k, val in rep.items() if k not in ("unique_roots", "unresolved_boxes", "status")},
            })
            if rep["status"] == "UNRESOLVED":
                return {
                    "status": "UNRESOLVED",
                    "certified": False,
                    "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
                    "sector_reports": sector_reports,
                    "elapsed_seconds": time.monotonic() - t_start,
                }

            flint.ctx.dps = dps
            S, I_v, lam_v = env.params_arb(dps)
            q = 1 - S
            mu = q / 2
            v = q / 3 - q * q / 4

            # Convert Krawczyk unique roots into physical candidate records (refine to full dps)
            for kr in rep["unique_roots"]:
                ob_sec = kr["outer_box"]
                ob = [rat_interval_to_arb(*arb_to_rat_bounds(x), dps=dps) for x in ob_sec]
                kr_full = _try_krawczyk_box(S, q, mu, v, I_v, lam_v, ob[0], ob[1], ob[2], ob[3], kr["sign"], kr["swap_coords"], contract_steps=6)
                kb = kr_full["kbox"] if kr_full is not None else [rat_interval_to_arb(*arb_to_rat_bounds(x), dps=dps) for x in kr["kbox"]]
                L_iv_full = kr_full["L_iv"] if kr_full is not None else rat_interval_to_arb(*arb_to_rat_bounds(kr["L_iv"]), dps=dps)
                t_iv_r, p_iv_r, b1_iv_r, b2_iv_r = kb
                q_iv_r = (t_iv_r * t_iv_r) / p_iv_r
                a_iv_r, c_iv_r = (p_iv_r, q_iv_r) if not kr["swap_coords"] else (q_iv_r, p_iv_r)
                alg_match = certify_root_algebraic_match(
                    env.S, env.I, env.lam, kr["sign"], kr["c1"], kr["c2"],
                    t_iv_r, a_iv_r, b1_iv_r, b2_iv_r, outer_box=[ob[0], ob[1] if not kr["swap_coords"] else (ob[0]*ob[0])/ob[1], ob[2], ob[3]], env=env
                )
                val_spec = alg_match.pop("value_spec", None)
                if val_spec is None:
                    val_spec = AlgebraicValueSpec(
                        kind="arb_only",
                        arb_fn=lambda d_p, o_box=ob, s_g=kr["sign"], sw_c=kr["swap_coords"]: _refine_krawczyk_loss(env, o_box, s_g, sw_c, d_p),
                    )
                candidates.append({
                    "kind": "KRAWCZYK_ROOT",
                    "sign": kr["sign"],
                    "chambers": (kr["c1"], kr["c2"]),
                    "symmetric": bool(alg_match.get("symmetric", False)),
                    "t_iv": t_iv_r,
                    "a_iv": a_iv_r,
                    "c_iv": c_iv_r,
                    "b1_iv": b1_iv_r,
                    "b2_iv": b2_iv_r,
                    "L_iv": L_iv_full,
                    "value_spec": val_spec,
                    "algebraic_certificate": alg_match,
                })

            # Handle unresolved boxes (interfaces, singular/repeated roots, seam a=c, pos-dim components)
            if rep["unresolved_boxes"]:
                clusters = _cluster_boxes([tuple(rat_interval_to_arb(*arb_to_rat_bounds(x), dps=dps) for x in bx) for bx in rep["unresolved_boxes"]])
                for cl in clusters:
                    T_cl, P_cl, B1_cl, B2_cl = cl
                    Q_cl = (T_cl * T_cl) / P_cl
                    A_cl, C_cl = (P_cl, Q_cl) if not swp else (Q_cl, P_cl)
                    Z_cl = sgn * T_cl
                    c1s = _compatible_codes(A_cl, Z_cl, B1_cl, sgn)
                    c2s = _compatible_codes(C_cl, Z_cl, B2_cl, sgn)
                    for c1 in c1s:
                        for c2 in c2s:
                            # Skip proved suboptimal chambers (Claim 5a & L5a)
                            if sgn > 0 and (c1 in ("---+", "--++") or c2 in ("---+", "--++")):
                                continue
                            if c1 == "++++" and c2 == "++++":
                                continue
                            alg_res = solve_chamber_box_algebraic(env, sgn, c1, c2, T_cl, A_cl, B1_cl, B2_cl)
                            if alg_res["status"] == "UNRESOLVED":
                                return {
                                    "status": "UNRESOLVED",
                                    "certified": False,
                                    "reason": f"Algebraic fallback unresolved on cluster in ({sgn}, {c1}, {c2}): {alg_res.get('reason')}",
                                    "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
                                    "sector_reports": sector_reports,
                                    "elapsed_seconds": time.monotonic() - t_start,
                                }
                            for r_item in alg_res["roots"]:
                                c_iv_r = (r_item["t_iv"] * r_item["t_iv"]) / r_item["a_iv"]
                                sym_flag = (
                                    I_cmp_1 == 0
                                    and r_item["sign"] == -1
                                    and r_item["chambers"][0] == r_item["chambers"][1]
                                    and r_item["a_iv"].overlaps(r_item["t_iv"])
                                    and r_item["b1_iv"].overlaps(r_item["b2_iv"])
                                )
                                candidates.append({
                                    **r_item,
                                    "c_iv": c_iv_r,
                                    "symmetric": sym_flag,
                                    "algebraic_certificate": {
                                        "match_type": "EXACT_ALGEBRAIC_CLUSTER_ISOLATION",
                                        "t_poly": r_item["t_poly"],
                                        "a_poly": r_item["a_poly"],
                                        "corner_signs": r_item["corner_signs"],
                                        "symmetric": sym_flag,
                                    },
                                })
                            for comp_item in alg_res["components"]:
                                candidates.append(comp_item)
            flint.ctx.dps = sector_dps
    finally:
        flint.ctx.dps = _prev_dps

    candidates = _deduplicate_candidates(candidates)

    # 6. Rigorous global comparison among non-axis candidates + axis optimum
    if not candidates:
        if J_ub_lt_axis:
            return {
                "status": "UNRESOLVED",
                "certified": False,
                "reason": "J_ub < axis proved but no non-axis stationary root survived",
                "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
                "sector_reports": sector_reports,
            }
        return {
            "status": "AXIS_ONLY_OPTIMAL",
            "certified": True,
            "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
            "axis_value": str(A_axis_expr),
            "axis_interval": str(A_axis_arb),
            "global_min_L_interval": str(A_axis_arb),
            "t_cut": t_cut,
            "t_cut_route": t_cut_route,
            "proof_route": "Small-t tail certification + exhaustive sector pruning (no non-axis candidates <= axis)",
            "global_minimizers": _axis_minimizers_list(I_cmp_1, mu, mu_e),
            "sector_reports": sector_reports,
            "elapsed_seconds": time.monotonic() - t_start,
        }

    # Find exact minimum among non-axis candidates using compare_algebraic_values
    try:
        winners = [candidates[0]]
        for cand in candidates[1:]:
            cmp_res, _ = compare_algebraic_values(env, cand["value_spec"], winners[0]["value_spec"])
            if cmp_res < 0:
                winners = [cand]
            elif cmp_res == 0:
                winners.append(cand)
        best_vs_axis, cmp_route = compare_algebraic_values(env, winners[0]["value_spec"], A_axis_spec)
    except UnresolvedAlgebraicComparison as exc:
        return {
            "status": "UNRESOLVED",
            "certified": False,
            "reason": f"Unresolved algebraic comparison: {exc}",
            "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
            "candidate_count": len(candidates),
            "sector_reports": sector_reports,
            "elapsed_seconds": time.monotonic() - t_start,
        }

    # 7. Classify the exact Task 2.4 outcome
    if best_vs_axis > 0:
        if J_ub_lt_axis:
            return {
                "status": "UNRESOLVED",
                "certified": False,
                "reason": "Inconsistency: J_ub < axis yet all isolated stationary values > axis",
                "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
            }
        return {
            "status": "AXIS_ONLY_OPTIMAL",
            "certified": True,
            "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
            "axis_value": str(A_axis_expr),
            "axis_interval": str(A_axis_arb),
            "global_min_L_interval": str(A_axis_arb),
            "t_cut": t_cut,
            "t_cut_route": t_cut_route,
            "axis_comparison": cmp_route,
            "non_axis_stationary_count": len(candidates),
            "global_minimizers": _axis_minimizers_list(I_cmp_1, mu, mu_e),
            "sector_reports": sector_reports,
            "elapsed_seconds": time.monotonic() - t_start,
        }

    minimizers: list[dict] = []
    for w in winners:
        minimizers.extend(_expand_minimizer_orbits(w, I_cmp_1))

    if best_vs_axis == 0:
        status = "AXIS_NON_AXIS_COEXISTENCE"
        minimizers.extend(_axis_minimizers_list(I_cmp_1, mu, mu_e))
    elif len(winners) > 1:
        status = "MULTI_PHASE_NON_AXIS_COEXISTENCE"
    else:
        status = "NON_AXIS_OPTIMAL"

    # Populate backward-compatible 'winner' summary using primary winner
    primary_w = winners[0]
    primary_min = minimizers[0]
    return {
        "status": status,
        "certified": True,
        "params": {"S": str(env.S), "I": str(env.I), "lam": str(env.lam)},
        "axis_value": str(A_axis_expr),
        "axis_interval": str(A_axis_arb),
        "global_min_L_interval": str(primary_w["L_iv"]),
        "axis_comparison": cmp_route,
        "witness_upper_bound": witness_info,
        "t_cut": t_cut,
        "t_cut_route": t_cut_route,
        "candidate_local_minima_count": len(candidates),
        "winning_phase_count": len(winners),
        "global_minimizers": minimizers,
        "winner": primary_min,
        "sector_reports": sector_reports,
        "elapsed_seconds": time.monotonic() - t_start,
    }


def solve_rational_triple(S_in, I_in, lam_in, seed_witness: tuple | None = None) -> dict:
    """Backward-compatible wrapper around solve_certified."""
    return solve_certified(S_in, I_in, lam_in, seed_witness=seed_witness)


if __name__ == "__main__":
    import json

    rep = solve_certified(sp.Rational(1, 2), sp.Integer(1), sp.Rational(1, 100))
    print(json.dumps(rep, indent=2))
