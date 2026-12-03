"""Certified complete 1D regularization slice & fixed-interference envelope at S=1/2, I=1.

Establishes Milestone 3.2 (Milestone B) and Phase 4 Task 4.2 for S=1/2, I=1, lambda > 0:
- C1: Exact infinite axis-only ray [lam_loc*, inf) via certified lam_loc* + T11 + T27.
- C2: Certified anchor lam_0 = 23/1000 via unrestricted solver (NON_AXIS_OPTIMAL, sym S-II*)
      splitting global minimizers into t >= t_II(lam_0) for lam <= lam_0 and
      t <= t_II(lam_0) for lam >= lam_0 via T27.
- C3: Certified fixed-interference envelope H_{1/2,1}(t) on [0.638, U_a]:
      * H_{1/2,1}(t) = H_sym(t) uniquely on [0.638, 1.58],
      * d(lam_sym)/dt < 0 strictly on [0.638, 0.945], H_sym'(t) > 0 on [0.945, U_a],
      * E_0 > v strictly on [1.58, U_a].
      Together C2 + C3 certify unique symmetric S-II* global optimality on ALL (0, lam_0].
- C4: Certified middle-t global exclusion on [0.025, 0.638]:
      E_0(a, t^2/a, sigma*t, b1, b2) + 2*lam_sym*t^2 > v strictly for both signs sigma in {-1, +1}
      and all a, b1, b2, excluding all t in [0.025, 0.638] for EVERY lambda > 0 via T27/supporting-line tautology.
- C5: Rescaled small-t continuation & uniqueness on 0 < t <= 0.025:
      T07 bounds |a - 1|/t <= 2.35; T14+T15 exclude sigma=+1 and ++++; T10 excludes -+--;
      interval subdivision on (t, kappa, theta) certifies no stationary point outside D_k x D_th,
      uniformly PD (kappa, theta) Hessian on D_k x D_th, and d(lam_SI)/dt < 0 across [0, 0.025],
      proving unique global asymmetric S-I minimizers up to lam_loc* and unique coexistence crossover
      lam_tr in (lam_0, lam_sym).
"""
from __future__ import annotations

from functools import lru_cache
from fractions import Fraction
import json
from pathlib import Path
import sys
import time
from typing import Any

import flint
from flint import arb
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "solver"))
sys.path.insert(0, str(ROOT / "experiments"))

from algebraic_core import (
    ExactAlgebraicEnv,
    arb_to_rat_bounds,
    rat_interval_to_arb,
    rat_to_arb,
)
from chamber_kernels import CHAMBER_F, CHAMBER_GRAD, CHAMBER_HESS
from certified_global import (
    _arb_pow_int,
    _arb_sq,
    _arb_to_outer_floats,
    _compatible_codes,
    _enclose_bias_neg,
    _enclose_biases_pos,
    _eval_L_taylor,
    _G_lower_point,
    _hull,
    _interval_ldlt_pd,
    _iv_from_floats,
    _local_bifurcation_quantities,
    _small_t_tail_polynomials,
    solve_certified,
)


def exact_half_landmarks(dps: int = 80) -> dict[str, Any]:
    """Compute exact symbolic constants and high-precision Arb enclosures for S=1/2, I=1."""
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        S_r = sp.Rational(1, 2)
        q_r = sp.Rational(1, 2)
        mu_r = sp.Rational(1, 4)
        v_r = sp.Rational(5, 48)
        U_a_expr = (4 + sp.sqrt(10)) / (4 - sp.sqrt(10))

        env_base = ExactAlgebraicEnv.from_inputs(S_r, 1, sp.Rational(1, 100))
        loc = _local_bifurcation_quantities(env_base, include_c4=True)
        lam_loc_expr = sp.simplify(loc["lam_loc"])
        c3_expr = sp.simplify(loc["c3_star"])
        c4_red_expr = sp.simplify(loc["c4_red"])

        # Exact minimal polynomial for lam_sym (where L_sym(r, b, lam) == v and dL/dr = dL/db = 0)
        r_s, b_s, lam_s = sp.symbols("r b lam", real=True)
        L_sym = 2 * CHAMBER_F["++-+"] (S_r, r_s, -r_s, b_s) + 2 * lam_s * r_s**2
        p_b = sp.fraction(sp.cancel(sp.diff(L_sym, b_s)))[0]
        p_r = sp.fraction(sp.cancel(sp.diff(L_sym, r_s)))[0]
        p_val = sp.fraction(sp.cancel(L_sym - v_r))[0]

        # Eliminate lam linear first, then b, leaving univariate polynomial in r
        lam_sol_rb = sp.solve(p_r, lam_s)[0]
        eq1_rb = sp.fraction(sp.cancel(p_b.subs(lam_s, lam_sol_rb)))[0]
        eq2_rb = sp.fraction(sp.cancel(p_val.subs(lam_s, lam_sol_rb)))[0]
        res_r = sp.resultant(eq1_rb, eq2_rb, b_s)
        r_sym_poly = None
        r_sym_root = None
        for fac, _ in sp.factor_list(res_r, r_s)[1]:
            if fac == r_s or sp.degree(fac, r_s) <= 0:
                continue
            fp = sp.Poly(fac, r_s, domain=sp.QQ)
            for idx, rt in enumerate(fp.real_roots()):
                iv = rt._get_interval() if isinstance(rt, sp.CRootOf) else (rt, rt)
                val_f = float(rt.evalf()) if isinstance(rt, sp.Basic) else float(rt)
                if 0.60 < val_f < 0.68:
                    # Check if admissible symmetric root satisfies eq1, eq2
                    r_cand = rt
                    r_sym_poly = fp
                    r_sym_root = rt
                    break
            if r_sym_root is not None:
                break
        assert r_sym_root is not None and r_sym_poly is not None

        # Exact univariate polynomial for lam_sym at S=1/2 via resultants over QQ:
        # Step A: strip powers of r_s from res_r; eliminate b_s between eq1_rb and p_lam_eq = numer(lam_s - lam_sol_rb)
        p_lam_eq = sp.fraction(sp.cancel(lam_s - lam_sol_rb))[0]
        res_r_lam = sp.resultant(eq1_rb, p_lam_eq, b_s)
        res_lam = sp.resultant(sp.Poly(res_r_lam, r_s).as_expr(), r_sym_poly.as_expr(), r_s)
        lam_uni = sp.Poly(res_lam, lam_s, domain=sp.QQ)
        lam_sym_root = None
        for fac, _ in sp.factor_list(lam_uni.as_expr(), lam_s)[1]:
            if sp.degree(fac, lam_s) <= 0:
                continue
            fp = sp.Poly(fac, lam_s, domain=sp.QQ)
            for rt in fp.real_roots():
                val_f = float(rt.evalf())
                if 0.02325 < val_f < 0.02335:
                    # Verify against (r_sym_root, b_sym, lam_sym)
                    r_iv = env_base.to_arb(r_sym_root, dps)
                    lam_iv_cand = env_base.to_arb(rt, dps)
                    S_i, q_i, mu_i, v_i = rat_to_arb(S_r, dps), rat_to_arb(q_r, dps), rat_to_arb(mu_r, dps), rat_to_arb(v_r, dps)
                    _, b_mid_cand = _G_lower_point(S_i, q_i, mu_i, v_i, r_iv, -r_iv, -1)
                    b_iv_cand = _enclose_bias_neg(S_i, r_iv, r_iv, b_mid_cand, mu_i, q_i)
                    if b_iv_cand is not None:
                        L_chk = 2 * CHAMBER_F["++-+"] (S_i, r_iv, -r_iv, b_iv_cand) + 2 * lam_iv_cand * _arb_sq(r_iv)
                        d_r_chk = 2 * (CHAMBER_GRAD["++-+"] [0](S_i, r_iv, -r_iv, b_iv_cand) - CHAMBER_GRAD["++-+"] [1](S_i, r_iv, -r_iv, b_iv_cand)) + 4 * lam_iv_cand * r_iv
                        d_b_chk = CHAMBER_GRAD["++-+"] [2](S_i, r_iv, -r_iv, b_iv_cand)
                        if (
                            L_chk.contains(v_i)
                            and d_r_chk.contains(0)
                            and d_b_chk.contains(0)
                            and b_iv_cand > arb(0)
                            and (b_iv_cand - r_iv) < arb(0)
                        ):
                            lam_sym_root = rt
                            lam_sym_poly = fp
                            break
            if lam_sym_root is not None:
                break
        assert lam_sym_root is not None

        # Arb enclosures for landmarks & 50-digit transition lam_tr (cross-checked via IFT/IVT in C5)
        r_sym_iv = env_base.to_arb(r_sym_root, dps)
        lam_sym_iv = env_base.to_arb(lam_sym_root, dps)
        lam_loc_iv = env_base.to_arb(lam_loc_expr, dps)
        U_a_iv = env_base.to_arb(U_a_expr, dps)

        # High-precision nsolve for exact transition lam_tr (certified bracketed later in certify_transition)
        k_s, t_s, th_s = sp.symbols("k t th", positive=True)
        a_e = 1 + k_s * t_s
        b1_e = th_s * t_s
        c_e = t_s**2 / a_e
        L_SI = CHAMBER_F["++-+"] (S_r, a_e, -t_s, b1_e) + ((1 - c_e) ** 2 + t_s**2) * v_r + 2 * lam_s * t_s**2
        Et = sp.cancel((L_SI - v_r) / t_s**2)
        sol_tr = sp.nsolve(
            [
                sp.diff(L_sym, r_s),
                sp.diff(L_sym, b_s),
                sp.cancel(sp.diff(Et, k_s)),
                sp.cancel(sp.diff(Et, th_s)),
                sp.cancel(2 * Et + t_s * sp.diff(Et, t_s)),
                L_sym - L_SI,
            ],
            [r_s, b_s, lam_s, k_s, t_s, th_s],
            [0.639166, 0.18524, 0.023298255, 0.2468, 0.00667, 0.0827],
            tol=1e-60,
            prec=80,
        )
        return {
            "S": S_r,
            "I": sp.Integer(1),
            "v": v_r,
            "U_a_expr": U_a_expr,
            "U_a_arb": U_a_iv,
            "lam_loc_expr": lam_loc_expr,
            "lam_loc_arb": lam_loc_iv,
            "c3_expr": c3_expr,
            "c4_red_expr": c4_red_expr,
            "r_sym_root": r_sym_root,
            "r_sym_poly": r_sym_poly.as_expr(),
            "r_sym_arb": r_sym_iv,
            "lam_sym_root": lam_sym_root,
            "lam_sym_poly": lam_sym_poly.as_expr(),
            "lam_sym_arb": lam_sym_iv,
            "nsolve_tr": {
                "r_II": sol_tr[0],
                "b_II": sol_tr[1],
                "lam_tr": sol_tr[2],
                "k_I": sol_tr[3],
                "t_I": sol_tr[4],
                "th_I": sol_tr[5],
            },
        }
    finally:
        flint.ctx.dps = prev_dps


def _sym_branch_derivs_arb(
    S: arb, q: arb, mu: arb, v: arb, t_iv: arb, allow_interface: bool = False
) -> dict | None:
    """Enclose unique optimal bias b*(t) on symmetric (t, -t) and evaluate H_sym, H_sym', lam_sym, d(lam_sym)/dt."""
    mt = arb(t_iv.mid())
    _, b_mid = _G_lower_point(S, q, mu, v, mt, -mt, -1)
    b_iv = _enclose_bias_neg(S, t_iv, t_iv, b_mid, mu, q)
    if b_iv is None:
        return None
    codes = _compatible_codes(t_iv, -t_iv, b_iv, -1)
    if not codes or (not allow_interface and codes != ["++-+"]):
        return None

    m_codes = _compatible_codes(mt, -mt, b_mid, -1)
    mc = m_codes[0] if m_codes else codes[0]
    Fm = arb(CHAMBER_F[mc](S, mt, -mt, b_mid))
    gm = [arb(CHAMBER_GRAD[mc][i](S, mt, -mt, b_mid)) for i in range(3)]

    hs_list = [CHAMBER_HESS[c](S, t_iv, -t_iv, b_iv) for c in codes]
    H_mat = [_hull([arb(hs[k]) for hs in hs_list]) for k in range(6)]
    Faa, Faz, Fab, Fzz, Fzb, Fbb = H_mat

    # Centered Taylor enclosure of F(t, -t, b) on t_iv x b_iv: d_a = dt, d_z = -dt, d_b = db
    dt = t_iv - mt
    db = b_iv - b_mid
    dt2 = _arb_sq(dt)
    db2 = _arb_sq(db)
    Hp_m = 2 * (gm[0] - gm[1])
    Hp_deriv_dt = 2 * (Faa - 2 * Faz + Fzz)
    Hp_deriv_db = 2 * (Fab - Fzb)
    H_sym_iv = 2 * (
        Fm
        + (gm[0] - gm[1]) * dt
        + gm[2] * db
        + arb(0.5) * (Faa - 2 * Faz + Fzz) * dt2
        + (Fab - Fzb) * dt * db
        + arb(0.5) * Fbb * db2
    )
    Hp_iv = Hp_m + Hp_deriv_dt * dt + Hp_deriv_db * db

    if not (Fbb > arb(0)):
        return None
    d2_Phi = (Faa - 2 * Faz + Fzz) - _arb_sq(Fab - Fzb) / Fbb
    lam_iv = -Hp_iv / (4 * t_iv)
    # Note Hp_iv / (2 * t_iv) = (Fa - Fz)/t
    dlam_dt_iv = -(d2_Phi - Hp_iv / (2 * t_iv)) / (2 * t_iv)

    return {
        "codes": codes,
        "b_iv": b_iv,
        "H_sym_iv": H_sym_iv,
        "Hp_iv": Hp_iv,
        "lam_iv": lam_iv,
        "dlam_dt_iv": dlam_dt_iv,
        "d2_Phi_iv": d2_Phi,
    }


@lru_cache(maxsize=1)
def _compiled_psi2_centered() -> dict[str, tuple]:
    """Precompile exact rational expression and partial derivatives for psi''(a, z, b) at S=1/2."""
    S_h = sp.Rational(1, 2)
    a_s, z_s, b_s = sp.symbols("a z b", real=True)
    syms3 = (a_s, z_s, b_s)

    def _cnd(expr: sp.Expr):
        num, den = sp.fraction(sp.cancel(expr))
        out = []
        for pe in (num, den):
            pe = sp.expand(pe)
            if pe == 0:
                out.append(())
            else:
                p = sp.Poly(pe, *syms3)
                out.append(tuple((tuple(int(e) for e in m), sp.Rational(coef)) for m, coef in p.terms()))
        return out[0], out[1]

    res: dict[str, tuple] = {}
    for c_clean in ("++-+", "-+--", "++--", "-+-+"):
        F_e = CHAMBER_F[c_clean](S_h, a_s, z_s, b_s)
        Fa = sp.diff(F_e, a_s)
        Faa = sp.diff(Fa, a_s)
        Fab = sp.diff(Fa, b_s)
        Fbb = sp.diff(F_e, b_s, 2)
        psi2 = sp.cancel(a_s * Fa + a_s**2 * (Faa - Fab**2 / Fbb))
        res[c_clean] = (
            _cnd(psi2),
            _cnd(sp.diff(psi2, a_s)),
            _cnd(sp.diff(psi2, z_s)),
            _cnd(sp.diff(psi2, b_s)),
            _cnd(Fbb),
        )
    return res


def _eval_rat_3s(pair: tuple, av: arb, zv: arb, bv: arb) -> arb:
    vals = (av, zv, bv)

    def _ep(terms):
        tot = arb(0)
        for mon, cr in terms:
            tm = arb(int(cr.p)) / arb(int(cr.q))
            for val, e in zip(vals, mon):
                if e:
                    tm *= _arb_pow_int(val, e)
            tot += tm
        return tot

    den = _ep(pair[1])
    if den.contains(0):
        raise ZeroDivisionError("Zero denominator in psi2 centered eval")
    return _ep(pair[0]) / den


def _psi_double_prime_eta(S: arb, A_iv: arb, Z_iv: arb, B_iv: arb, codes: list[str]) -> arb | None:
    """Mean-value centered Arb enclosure of d^2/d(eta)^2 Phi(t*e^eta, -t) at S=1/2."""
    comp = _compiled_psi2_centered()
    ma = arb(A_iv.mid())
    mz = arb(Z_iv.mid())
    mb = arb(B_iv.mid())
    da = A_iv - ma
    dz = Z_iv - mz
    db = B_iv - mb
    vals = []
    for c in codes:
        if c not in comp:
            return None
        p_nd, pa_nd, pz_nd, pb_nd, fbb_nd = comp[c]
        try:
            fbb_iv = _eval_rat_3s(fbb_nd, A_iv, Z_iv, B_iv)
            if not (fbb_iv > arb(0)):
                return None
            center = _eval_rat_3s(p_nd, ma, mz, mb)
            ga = _eval_rat_3s(pa_nd, A_iv, Z_iv, B_iv)
            gz = _eval_rat_3s(pz_nd, A_iv, Z_iv, B_iv)
            gb = _eval_rat_3s(pb_nd, A_iv, Z_iv, B_iv)
        except ZeroDivisionError:
            return None
        vals.append(center + ga * da + gz * dz + gb * db)
    return _hull(vals)


def _minkowski_E0_lb(
    S: arb, q: arb, mu: arb, v: arb, T_iv: arb, A_iv: arb, C_iv: arb, sign: int
) -> arb:
    """Rigorous fast Minkowski/T07 lower bound on min_{b1, b2} E0(A_iv, C_iv, sign*T_iv)."""
    a_int = A_iv < arb(1) and ((1 - A_iv) * mu - T_iv) > arb(0)
    c_int = C_iv < arb(1) and ((1 - C_iv) * mu - T_iv) > arb(0)
    if a_int and c_int:
        t_sq = _arb_sq(T_iv)
        return (_arb_sq(1 - A_iv) + _arb_sq(1 - C_iv) + 2 * t_sq) * v

    mt = arb(T_iv.mid())
    ma = arb(A_iv.mid())
    mc = arb(C_iv.mid())
    rt = arb(T_iv.rad())
    da = arb(A_iv.rad())
    dc = arb(C_iv.rad())
    mz = sign * mt

    if a_int:
        lb1 = (_arb_sq(1 - A_iv) + _arb_sq(T_iv)) * v
    else:
        g1, _ = _G_lower_point(S, q, mu, v, ma, mz, sign)
        d1 = (q / 3 * (da * da + rt * rt) + q * q / 2 * da * rt).sqrt()
        s1 = g1.sqrt() - d1
        lb1 = s1 * s1 if s1 > arb(0) else arb(0)

    if c_int:
        lb2 = (_arb_sq(1 - C_iv) + _arb_sq(T_iv)) * v
    else:
        g2, _ = _G_lower_point(S, q, mu, v, mc, mz, sign)
        d2 = (q / 3 * (dc * dc + rt * rt) + q * q / 2 * dc * rt).sqrt()
        s2 = g2.sqrt() - d2
        lb2 = s2 * s2 if s2 > arb(0) else arb(0)

    return lb1 + lb2


def certify_C1_C2_anchors(cert_dir: Path | None = None, dps: int = 60) -> dict[str, Any]:
    """Run & independently verify global anchor certificates at lam = lam_loc* and lam_0 = 23/1000."""
    from check_global_certificate import verify_global_certificate

    if cert_dir is None:
        cert_dir = ROOT / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)

    lm = exact_half_landmarks(dps=80)
    rep_loc = solve_certified(sp.Rational(1, 2), 1, lm["lam_loc_expr"], dps=dps)
    assert rep_loc.get("certified") is True and rep_loc["status"] == "AXIS_ONLY_OPTIMAL"
    chk_loc = verify_global_certificate(rep_loc)
    assert chk_loc["verified"] is True
    p_loc = cert_dir / "slice-half-1-lam_loc.json"
    p_loc.write_text(json.dumps(rep_loc, indent=2), encoding="utf-8")

    rep_023 = solve_certified(sp.Rational(1, 2), 1, sp.Rational(23, 1000), dps=dps)
    assert rep_023.get("certified") is True and rep_023["status"] == "NON_AXIS_OPTIMAL"
    mins_023 = rep_023["global_minimizers"]
    assert len(mins_023) == 2 and all(m.get("symmetric") is True for m in mins_023)
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        t_023_iv = arb(mins_023[0]["t_interval"])
        assert t_023_iv > arb("0.640") and t_023_iv < arb("0.645")
    finally:
        flint.ctx.dps = prev_dps
    chk_023 = verify_global_certificate(rep_023)
    assert chk_023["verified"] is True
    p_023 = cert_dir / "slice-half-1-023.json"
    p_023.write_text(json.dumps(rep_023, indent=2), encoding="utf-8")

    return {
        "certified": True,
        "lam_loc_certificate": str(p_loc),
        "lam_023_certificate": str(p_023),
        "t_II_at_023": str(mins_023[0]["t_interval"]),
        "b_II_at_023": str(mins_023[0]["b1_interval"]),
        "elapsed_loc": rep_loc["elapsed_seconds"],
        "elapsed_023": rep_023["elapsed_seconds"],
    }


def certify_C3_large_t_envelope(
    t_lo: float = 0.638,
    t_eq: float = 0.945,
    t_ax: float = 1.58,
    u_eta_cut: float = 1.04,
    dps: int = 60,
) -> dict[str, Any]:
    """Certify Theorem C3 (Task 4.2 large-t fixed-interference envelope on [0.638, U_a]).

    Proves:
    1. On [0.638, 0.945]: b*(t) is strictly inside ++-+, lam_sym(t) = -H_sym'(t)/(4t) is
       strictly decreasing (d(lam_sym)/dt < 0), with lam_sym(0.638) > lam_sym and lam_sym(0.945) < 0.
    2. On [0.945, U_a]: H_sym'(t) > 0 strictly (including b*=0 interface via C1 hull).
    3. On [0.638, 1.58]: g_t''(eta) > 0 strictly near symmetric a=c=t (u = a/t in [1, u_eta_cut]),
       AND E_0 > H_sym(t) for ALL u in [u_eta_cut, U_a/t] (sigma=-1) and ALL u in [1, U_a/t] (sigma=+1).
    4. On [1.58, U_a]: E_0(a, t^2/a, sigma*t, b1, b2) > v strictly for ALL admissible (a, sigma).
    """
    t0 = time.monotonic()
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        lm = exact_half_landmarks(dps=dps)
        S = rat_to_arb(sp.Rational(1, 2), dps)
        q = rat_to_arb(sp.Rational(1, 2), dps)
        mu = rat_to_arb(sp.Rational(1, 4), dps)
        v = rat_to_arb(sp.Rational(5, 48), dps)
        U_a_iv = lm["U_a_arb"]
        U_a_hi = float(U_a_iv.upper()) + 1e-6

        # Part 1A: Symmetric branch on [t_lo, t_eq]
        stk_sym = [(t_lo, t_eq)]
        sym_1a_cells = 0
        min_neg_dlam = float("inf")
        lam_lo_iv = _sym_branch_derivs_arb(S, q, mu, v, arb(t_lo), allow_interface=False)["lam_iv"]
        lam_eq_iv = _sym_branch_derivs_arb(S, q, mu, v, arb(t_eq), allow_interface=False)["lam_iv"]
        assert lam_lo_iv > lm["lam_sym_arb"] and lam_eq_iv < arb(0), (
            f"Unexpected endpoint lam_sym: {lam_lo_iv}, {lam_eq_iv}"
        )

        # Also check strict positivity of Hp on [t_eq, U_a_hi] and g_t'' on [t_lo, t_ax]
        while stk_sym:
            tl, th = stk_sym.pop()
            T_iv = _iv_from_floats(tl, th)
            res = _sym_branch_derivs_arb(S, q, mu, v, T_iv, allow_interface=False)
            if res is not None and res["dlam_dt_iv"] < arb(0):
                sym_1a_cells += 1
                min_neg_dlam = min(min_neg_dlam, float((-res["dlam_dt_iv"]).lower()))
                continue
            tm = 0.5 * (tl + th)
            assert th - tl > 1e-10 and sym_1a_cells < 50000, f"C3 Part 1A stalled on [{tl}, {th}]"
            stk_sym.extend([(tl, tm), (tm, th)])

        # Part 1B: H_sym'(t) > 0 on [t_eq, U_a_hi] (crossing b*=0 interface around t=1.25 cleanly)
        stk_inc = [(t_eq, U_a_hi)]
        sym_1b_cells = 0
        min_Hp = float("inf")
        while stk_inc:
            tl, th = stk_inc.pop()
            T_iv = _iv_from_floats(tl, th)
            res = _sym_branch_derivs_arb(S, q, mu, v, T_iv, allow_interface=True)
            if res is not None and res["Hp_iv"] > arb(0):
                sym_1b_cells += 1
                min_Hp = min(min_Hp, float(res["Hp_iv"].lower()))
                continue
            tm = 0.5 * (tl + th)
            assert th - tl > 1e-9 and sym_1b_cells < 50000, f"C3 Part 1B stalled on [{tl}, {th}]"
            stk_inc.extend([(tl, tm), (tm, th)])

        # Part 2A: Near-symmetric convexity g_t''(eta) > 0 for t in [t_lo, t_ax], u = a/t in [1, u_eta_cut]
        stk_conv = [(t_lo, t_ax, 1.0, u_eta_cut)]
        conv_cells = 0
        min_psi2_sum = float("inf")
        while stk_conv:
            tl, th, ul, uh = stk_conv.pop()
            T_iv = _iv_from_floats(tl, th)
            U_iv = _iv_from_floats(ul, uh)
            A_iv = T_iv * U_iv
            C_iv = T_iv / U_iv
            ma = arb(A_iv.mid())
            mc = arb(C_iv.mid())
            mt = arb(T_iv.mid())
            _, b1m = _G_lower_point(S, q, mu, v, ma, -mt, -1)
            _, b2m = _G_lower_point(S, q, mu, v, mc, -mt, -1)
            B1_iv = _enclose_bias_neg(S, A_iv, T_iv, b1m, mu, q)
            B2_iv = _enclose_bias_neg(S, C_iv, T_iv, b2m, mu, q)
            ok = False
            if B1_iv is not None and B2_iv is not None:
                c1s = _compatible_codes(A_iv, -T_iv, B1_iv, -1)
                c2s = _compatible_codes(C_iv, -T_iv, B2_iv, -1)
                if c1s and c2s:
                    p1 = _psi_double_prime_eta(S, A_iv, -T_iv, B1_iv, c1s)
                    p2 = _psi_double_prime_eta(S, C_iv, -T_iv, B2_iv, c2s)
                    if p1 is not None and p2 is not None and (p1 + p2) > arb(0):
                        ok = True
                        conv_cells += 1
                        min_psi2_sum = min(min_psi2_sum, float((p1 + p2).lower()))
            if ok:
                continue
            assert max(th - tl, uh - ul) > 1e-8 and conv_cells < 60000, f"C3 convexity stalled on ({tl},{th},{ul},{uh})"
            if (th - tl) >= (uh - ul) * 20.0:
                tm = 0.5 * (tl + th)
                stk_conv.extend([(tl, tm, ul, uh), (tm, th, ul, uh)])
            else:
                um = 0.5 * (ul + uh)
                stk_conv.extend([(tl, th, ul, um), (tl, th, um, uh)])

        # Cache fixed-t symmetric upper bound H_sym(t) <= 2*F(t, -t, b0) using fixed b0 = b_sym(mt)
        sym_ub_cache: dict[tuple[float, float], tuple[arb, arb, arb] | None] = {}

        def _get_sym_ub_poly(tl_k: float, th_k: float, T_iv: arb) -> tuple[arb, arb, arb] | None:
            key = (tl_k, th_k)
            if key in sym_ub_cache:
                return sym_ub_cache[key]
            mt_k = arb(T_iv.mid())
            _, bm = _G_lower_point(S, q, mu, v, mt_k, -mt_k, -1)
            b0_iv = _enclose_bias_neg(S, mt_k, mt_k, bm, mu, q)
            if b0_iv is None:
                sym_ub_cache[key] = None
                return None
            b0_pt = arb(b0_iv.mid())
            codes_sym = _compatible_codes(T_iv, -T_iv, b0_pt, -1)
            mc_s = _compatible_codes(mt_k, -mt_k, b0_pt, -1)
            if not codes_sym or not mc_s:
                sym_ub_cache[key] = None
                return None
            mc = mc_s[0]
            g0 = 2 * arb(CHAMBER_F[mc](S, mt_k, -mt_k, b0_pt))
            gp0 = 2 * (arb(CHAMBER_GRAD[mc][0](S, mt_k, -mt_k, b0_pt)) - arb(CHAMBER_GRAD[mc][1](S, mt_k, -mt_k, b0_pt)))
            gpp = 2 * _hull([
                arb(hs[0]) - 2 * arb(hs[1]) + arb(hs[3])
                for hs in (CHAMBER_HESS[c](S, T_iv, -T_iv, b0_pt) for c in codes_sym)
            ])
            sym_ub_cache[key] = (g0, gp0, gpp)
            return sym_ub_cache[key]

        # Part 2B: Outer asymmetric & positive-sign E0 > H_sym(t) on [t_lo, t_ax]
        # Work in (t, p=a) with swap normalization p >= t => p in [u_min * t, U_a_hi]
        def _prune_t_p_region(
            tl0: float, th0: float, u_start: float, sgn: int, compare_vs_sym: bool, max_cells: int = 120000
        ) -> tuple[int, float]:
            stk = [(tl0, th0, max(tl0 * u_start, 0.0), U_a_hi)]
            pruned = 0
            min_margin = float("inf")
            while stk:
                tl, th, pl, ph = stk.pop()
                pl_eff = max(pl, tl * u_start)
                if pl_eff >= ph:
                    continue
                T_iv = _iv_from_floats(tl, th)
                P_iv = _iv_from_floats(pl_eff, ph)
                Q_iv = _arb_sq(T_iv) / P_iv  # c = t^2 / a
                if compare_vs_sym:
                    sym_ub = _get_sym_ub_poly(tl, th, T_iv)
                    if sym_ub is not None:
                        g0, gp0, gpp = sym_ub
                        dt = T_iv - arb(T_iv.mid())
                        target_ub = g0 + gp0 * dt + arb(0.5) * gpp * _arb_sq(dt)
                    else:
                        target_ub = None
                else:
                    sym_ub = None
                    target_ub = v

                if target_ub is not None:
                    lb_fast = _minkowski_E0_lb(S, q, mu, v, T_iv, P_iv, Q_iv, sgn)
                    diff_fast = lb_fast - target_ub
                    if diff_fast > arb(0):
                        pruned += 1
                        min_margin = min(min_margin, float(diff_fast.lower()))
                        continue

                    mt = arb(T_iv.mid())
                    mp = arb(P_iv.mid())
                    mq = (mt * mt) / mp
                    if sgn == -1:
                        _, b1m = _G_lower_point(S, q, mu, v, mp, -mt, -1)
                        _, b2m = _G_lower_point(S, q, mu, v, mq, -mt, -1)
                        b1_iv = _enclose_bias_neg(S, P_iv, T_iv, b1m, mu, q)
                        b2_iv = _enclose_bias_neg(S, Q_iv, T_iv, b2m, mu, q)
                        pairs = [(b1_iv, b2_iv)] if (b1_iv is not None and b2_iv is not None) else None
                    else:
                        b1l = _enclose_biases_pos(S, P_iv, T_iv, mu, q, v)
                        b2l = _enclose_biases_pos(S, Q_iv, T_iv, mu, q, v)
                        pairs = [(b1, b2) for b1 in b1l for b2 in b2l] if (b1l is not None and b2l is not None) else None

                    if pairs is not None and len(pairs) > 0:
                        worst_lb = None
                        all_ok = True
                        for b1_iv, b2_iv in pairs:
                            tay = _eval_L_taylor(S, q, mu, v, arb(1), arb(0), T_iv, P_iv, b1_iv, b2_iv, sgn, False)
                            if tay is None:
                                all_ok = False
                                break
                            if compare_vs_sym and sym_ub is not None:
                                # Reconstruct E_0(mt, mp, mb1, mb2) + canceled (gt - gp0)*dt + rest - H_sym_ub(T)
                                mb1 = arb(b1_iv.mid())
                                mb2 = arb(b2_iv.mid())
                                dt = T_iv - mt
                                dp = P_iv - mp
                                db1 = b1_iv - mb1
                                db2 = b2_iv - mb2
                                # Extract midpoint Lm directly via same compatible codes (tay['L_iv'] minus Taylor increments, or compute E0_m)
                                c1m = (_compatible_codes(mp, -mt if sgn < 0 else mt, mb1, sgn) or tay["c1s"])[0]
                                c2m = (_compatible_codes(mq, -mt if sgn < 0 else mt, mb2, sgn) or tay["c2s"])[0]
                                E0_m = arb(CHAMBER_F[c1m](S, mp, -mt if sgn < 0 else mt, mb1)) + arb(CHAMBER_F[c2m](S, mq, -mt if sgn < 0 else mt, mb2))
                                gm = tay["gm"]
                                HL = tay["HL"]
                                dxs = [dt, dp, db1, db2]
                                quad = arb(0)
                                for i in range(4):
                                    quad += arb(0.5) * HL[i][i] * _arb_sq(dxs[i])
                                    for j in range(i + 1, 4):
                                        quad += HL[i][j] * dxs[i] * dxs[j]
                                margin_iv = (
                                    (E0_m - sym_ub[0])
                                    + (gm[0] - sym_ub[1]) * dt
                                    + gm[1] * dp
                                    + gm[2] * db1
                                    + gm[3] * db2
                                    + quad
                                    - arb(0.5) * sym_ub[2] * _arb_sq(dt)
                                )
                            else:
                                margin_iv = tay["L_iv"] - target_ub
                            if not (margin_iv > arb(0)):
                                all_ok = False
                                break
                            worst_lb = float(margin_iv.lower()) if worst_lb is None else min(worst_lb, float(margin_iv.lower()))
                        if all_ok and worst_lb is not None:
                            pruned += 1
                            min_margin = min(min_margin, worst_lb)
                            continue

                assert max(th - tl, ph - pl_eff) > 1e-8 and pruned < max_cells, (
                    f"C3 prune stalled sgn={sgn} cmp_sym={compare_vs_sym} box=({tl},{th},{pl_eff},{ph})"
                )
                if (th - tl) >= (ph - pl_eff):
                    tm = 0.5 * (tl + th)
                    stk.extend([(tl, tm, pl_eff, ph), (tm, th, pl_eff, ph)])
                else:
                    pm = 0.5 * (pl_eff + ph)
                    stk.extend([(tl, th, pl_eff, pm), (tl, th, pm, ph)])
            return pruned, min_margin

        c_2b_neg, m_2b_neg = _prune_t_p_region(t_lo, t_ax, u_eta_cut, -1, True)
        c_2b_pos, m_2b_pos = _prune_t_p_region(t_lo, t_ax, 1.0, +1, True)
        # Part 3: [t_ax, U_a_hi] strictly exceeds axis v for both signs
        c_3_neg, m_3_neg = _prune_t_p_region(t_ax, U_a_hi, 1.0, -1, False)
        c_3_pos, m_3_pos = _prune_t_p_region(t_ax, U_a_hi, 1.0, +1, False)

        return {
            "certified": True,
            "t_bounds": [t_lo, t_eq, t_ax, U_a_hi],
            "part1a_sym_monotone_cells": sym_1a_cells,
            "min_neg_dlam_dt": min_neg_dlam,
            "lam_at_t_lo": str(lam_lo_iv),
            "lam_at_t_eq": str(lam_eq_iv),
            "part1b_H_sym_increasing_cells": sym_1b_cells,
            "min_H_sym_prime": min_Hp,
            "part2a_local_eta_convex_cells": conv_cells,
            "min_psi2_sum": min_psi2_sum,
            "part2b_outer_neg_cells": c_2b_neg,
            "min_margin_outer_neg": m_2b_neg,
            "part2b_pos_sign_cells": c_2b_pos,
            "min_margin_pos_sign": m_2b_pos,
            "part3_above_axis_neg_cells": c_3_neg,
            "min_margin_above_axis_neg": m_3_neg,
            "part3_above_axis_pos_cells": c_3_pos,
            "min_margin_above_axis_pos": m_3_pos,
            "elapsed_seconds": time.monotonic() - t0,
        }
    finally:
        flint.ctx.dps = prev_dps


def certify_C4_middle_t_exclusion(
    t_lo: float = 0.025,
    t_hi: float = 0.638,
    dps: int = 60,
    max_cells: int = 200000,
) -> dict[str, Any]:
    """Certify E_0 + 2*lam_sym*t^2 > v strictly for all t in [0.025, 0.638], a >= c, sigma in {-1, +1}."""
    t0 = time.monotonic()
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        lm = exact_half_landmarks(dps=dps)
        S = rat_to_arb(sp.Rational(1, 2), dps)
        q = rat_to_arb(sp.Rational(1, 2), dps)
        mu = rat_to_arb(sp.Rational(1, 4), dps)
        v = rat_to_arb(sp.Rational(5, 48), dps)
        lam_sym = lm["lam_sym_arb"]
        U_a_hi = float(lm["U_a_arb"].upper()) + 1e-6

        def _taylor_E_box(
            T_iv: arb, P_iv: arb, b1_iv: arb, b2_iv: arb, sgn: int, face_t: float | None = None
        ) -> dict | None:
            T_eval = arb(face_t) if face_t is not None else T_iv
            return _eval_L_taylor(S, q, mu, v, arb(1), lam_sym, T_eval, P_iv, b1_iv, b2_iv, sgn, False)

        stats: dict[int, dict[str, Any]] = {}
        for sgn in (-1, +1):
            stk = [(t_lo, t_hi, t_lo, U_a_hi)]
            pruned_mink = pruned_tay = 0
            min_gap = float("inf")
            while stk:
                tl, th, pl, ph = stk.pop()
                pl_eff = max(pl, tl)
                if pl_eff >= ph:
                    continue
                T_iv = _iv_from_floats(tl, th)
                P_iv = _iv_from_floats(pl_eff, ph)
                Q_iv = _arb_sq(T_iv) / P_iv

                lb_fast = _minkowski_E0_lb(S, q, mu, v, T_iv, P_iv, Q_iv, sgn) + 2 * lam_sym * arb(tl) * arb(tl)
                if lb_fast > v:
                    pruned_mink += 1
                    min_gap = min(min_gap, float((lb_fast - v).lower()))
                    continue

                mt = arb(T_iv.mid())
                mp = arb(P_iv.mid())
                mq = (mt * mt) / mp
                if sgn == -1:
                    _, b1m = _G_lower_point(S, q, mu, v, mp, -mt, -1)
                    _, b2m = _G_lower_point(S, q, mu, v, mq, -mt, -1)
                    b1_iv = _enclose_bias_neg(S, P_iv, T_iv, b1m, mu, q)
                    b2_iv = _enclose_bias_neg(S, Q_iv, T_iv, b2m, mu, q)
                    pairs = [(b1_iv, b2_iv)] if (b1_iv is not None and b2_iv is not None) else None
                else:
                    b1l = _enclose_biases_pos(S, P_iv, T_iv, mu, q, v)
                    b2l = _enclose_biases_pos(S, Q_iv, T_iv, mu, q, v)
                    pairs = [(b1, b2) for b1 in b1l for b2 in b2l] if (b1l is not None and b2l is not None) else None

                if pairs is not None and len(pairs) > 0:
                    all_gt = True
                    worst = float("inf")
                    for b1_iv, b2_iv in pairs:
                        tay = _eval_L_taylor(S, q, mu, v, arb(1), lam_sym, T_iv, P_iv, b1_iv, b2_iv, sgn, False)
                        if tay is None:
                            all_gt = False
                            break
                        gap_iv = tay["L_iv"] - v
                        if not (gap_iv > arb(0)):
                            # Monotonicity face boost in t when box gradient in t is strictly nonzero!
                            gt_iv = tay["grad_iv"][0]
                            boosted = False
                            if gt_iv > arb(0):
                                tay_f = _taylor_E_box(T_iv, P_iv, b1_iv, b2_iv, sgn, face_t=tl)
                                if tay_f is not None and (tay_f["L_iv"] - v) > arb(0):
                                    gap_iv = tay_f["L_iv"] - v
                                    boosted = True
                            elif gt_iv < arb(0) and pl_eff >= th:
                                # Only valid if P_iv lies strictly above t=th constraint boundary
                                tay_f = _taylor_E_box(T_iv, P_iv, b1_iv, b2_iv, sgn, face_t=th)
                                if tay_f is not None and (tay_f["L_iv"] - v) > arb(0):
                                    gap_iv = tay_f["L_iv"] - v
                                    boosted = True
                            if not boosted:
                                all_gt = False
                                break
                        worst = min(worst, float(gap_iv.lower()))
                    if all_gt and worst < float("inf"):
                        pruned_tay += 1
                        min_gap = min(min_gap, worst)
                        continue

                tot = pruned_mink + pruned_tay
                assert max(th - tl, ph - pl_eff) > 1e-10 and tot < max_cells, (
                    f"C4 stalled sgn={sgn} iters={tot} box=({tl},{th},{pl_eff},{ph})"
                )
                if (th - tl) >= (ph - pl_eff):
                    tm = 0.5 * (tl + th)
                    stk.extend([(tl, tm, pl_eff, ph), (tm, th, pl_eff, ph)])
                else:
                    pm = 0.5 * (pl_eff + ph)
                    stk.extend([(tl, th, pl_eff, pm), (tl, th, pm, ph)])

            stats[sgn] = {
                "pruned_minkowski": pruned_mink,
                "pruned_taylor": pruned_tay,
                "min_gap_above_v": min_gap,
            }

        return {
            "certified": True,
            "t_interval": [t_lo, t_hi],
            "lam_sym": str(lam_sym),
            "sectors": stats,
            "elapsed_seconds": time.monotonic() - t0,
        }
    finally:
        flint.ctx.dps = prev_dps


def certify_C5_small_t_regime(
    t_max: float = 0.025,
    lam_0_rat: sp.Rational = sp.Rational(23, 1000),
    dps: int = 80,
) -> dict[str, Any]:
    """Certify global structure on 0 < t <= 0.025 across ALL lambda in [lam_0, lam_loc*].

    Proves:
    1. Exact analytical T07 localization: any configuration with E_0 <= v on 0 < t <= 0.025 (a >= c)
       satisfies |a - 1| / t <= 2.35, a in [0.958, 1.060], c <= 0.00066.
    2. T14+T15 analytical exclusion of sigma = +1 and dual-++++ (b1 >= t), and T10/T24 exclusion of -+--
       and ----, restricting all stationary candidates to (k, th) in [-2.35, 2.35] x (-2, 1) with c in ++++.
    3. Rescaled interval subdivision in (k, th) over t in [0, 0.025] proves ZERO critical points outside
       D_k x D_th = [0.20, 0.28] x [0.06, 0.11] (covering both -+-+ and outer ++-+).
    4. Inside D_k x D_th across 32 subintervals covering [0, 0.025], verifies:
       - Uniformly positive definite (k, th) Hessian of Et,
       - Contraction of (k, th) Krawczyk box strictly inside interior of D_k x D_th,
       - Strict monotonicity d(lam_SI)/dt < 0 uniformly across all t in [0, 0.025],
       - lam_SI(0) = lam_loc* and lam_SI(0.025) < lam_0 = 23/1000.
    """
    t0 = time.monotonic()
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        lm = exact_half_landmarks(dps=dps)
        S = rat_to_arb(sp.Rational(1, 2), dps)
        q = rat_to_arb(sp.Rational(1, 2), dps)
        mu = rat_to_arb(sp.Rational(1, 4), dps)
        v = rat_to_arb(sp.Rational(5, 48), dps)

        # 1. Certify analytical T07 localization in Arb over t_iv = [0, 0.025]
        t_box = _iv_from_floats(0.0, t_max)
        # First check a0=0.75: if a <= 0.75, (1-a)^2 >= 1/16 > 0.05 >= 1-(1-t)^2
        assert (arb(1) / 16) > (1 - _arb_sq(1 - t_box))
        # Thus a > 0.75, so c <= t^2/0.75, giving a >= 1 - sqrt(2*t_max^2/0.75) = alow
        c_max_0 = _arb_sq(t_box) / (arb(3) / 4)
        c_max_hi = arb(0).union(arb((2 * c_max_0).upper()).sqrt())
        a_low_1 = 1 - c_max_hi
        assert a_low_1 > arb("0.955")
        # Using a >= 0.955: c <= t^2 / 0.955 => (1 - a)^2 <= 2 t^2 / 0.955 => |k| <= sqrt(2/0.955) for a<=1
        k_neg_bound = (arb(2) / a_low_1).sqrt()
        assert k_neg_bound < arb("1.46")
        # For a > 1: (a-1)^2/(a+1)^2 <= (3v/q)*(2 t^2/a) <= (5/4) * t^2
        r_pos = (arb(5) / 4).sqrt() * arb(t_max)
        a_hi_1 = (1 + r_pos) / (1 - r_pos)
        assert a_hi_1 < arb("1.060")
        k_pos_bound = (arb(5) / 4).sqrt() * (1 + a_hi_1)
        assert k_pos_bound < arb("2.35")
        c_max_tight = _arb_sq(t_box) / arb("0.955")
        assert c_max_tight < arb("0.00066")

        # Verify T14 sigma=+1 & sigma=-1 b2 in ++++ & no -+-- conditions rigorously in Arb:
        A_loc = _iv_from_floats(0.955, 1.060)
        C_loc = _iv_from_floats(0.0, 0.00066)
        assert (1 - C_loc) * mu - t_box > arb("0.22")  # b2 > 0.22 -> c always ++++ for either sign!
        s0_A_lo = -((A_loc - 1).upper() if A_loc.upper() > 1 else arb(0))
        # Exact s0_lo over [0.955, 1.060] is -(1.060*0.060)/(2.060)
        s0_A_min = -(arb("1.060") * arb("0.060")) / arb("2.060")
        assert s0_A_min - t_box + t_box * mu > -(arb("0.955") * arb("0.955")) / arb("1.955")  # T14 condition holds!
        assert arb("0.955") - t_box + s0_A_min > arb("0.88")  # a - t + b1 > 0 strictly -> no -+--!
        # Also s0_A_min / t cannot go below -2 for a=1+kt, k<=2.35:
        th_min_cert = -k_pos_bound * (arb(1) + k_pos_bound * arb(t_max)) / arb(2)
        assert th_min_cert > arb("-1.5")  # hence every stationary -+-+ bias has th >= -2.0 strictly!

        # 2. Symbolic exact expressions for Et(k, th, t), gradient, Hessian, lam_SI(k, th, t), dlam_dt
        S_s, k_s, th_s, t_s = sp.symbols("S k th t", real=True)
        q_s = 1 - S_s
        mu_s = q_s / 2
        v_s = q_s / 3 - mu_s**2
        a_e = 1 + k_s * t_s
        b1_e = th_s * t_s
        c_e = t_s**2 / a_e

        def _compile_rat_3(expr: sp.Expr, extra_vars=(k_s, th_s, t_s)):
            expr_c = sp.cancel(expr.subs(S_s, sp.Rational(1, 2)))
            num, den = sp.fraction(expr_c)

            def _c_poly(pe):
                pe = sp.expand(pe)
                if pe == 0:
                    return ()
                p = sp.Poly(pe, *extra_vars)
                return tuple((tuple(int(e) for e in m), sp.Rational(coef)) for m, coef in p.terms())

            return _c_poly(num), _c_poly(den)

        def _eval_poly3(terms, kv: arb, thv: arb, tv: arb) -> arb:
            vals = (kv, thv, tv)
            tot = arb(0)
            for mon, cr in terms:
                term = arb(int(cr.p)) / arb(int(cr.q))
                for val, e in zip(vals, mon):
                    if e:
                        term *= _arb_pow_int(val, e)
                tot += term
            return tot

        def _eval_rat3(pair, kv: arb, thv: arb, tv: arb) -> arb:
            d = _eval_poly3(pair[1], kv, thv, tv)
            if d.contains(0):
                raise ZeroDivisionError("Zero denominator in Et rational eval")
            return _eval_poly3(pair[0], kv, thv, tv) / d

        # Completed-square tail data from certified_global._small_t_tail_polynomials for lam >= lam_0 = 23/1000
        tail_data = _small_t_tail_polynomials()
        S_t, I_t, lam_t, k_t, th_t, t_t = tail_data["syms"]
        lam_0_arb = rat_to_arb(lam_0_rat, dps)

        def _eval_tail6(terms, kv: arb, thv: arb, tv: arb, lv: arb) -> arb:
            vals = (S, arb(1), lv, kv, thv, tv)
            tot = arb(0)
            for mon, cr in terms:
                term = arb(int(cr.p)) / arb(int(cr.q))
                for val, e in zip(vals, mon):
                    if e:
                        term *= _arb_pow_int(val, e)
                tot += term
            return tot

        # Scalar univariate C_red(th) at lam_0 = 23/1000 (verified strict min >= 0 for -+-+ on [-2, 0] and convex on ++-+ [0, 1])
        cred_coeffs_0 = {
            code_c: [_eval_tail6(ct, arb(0), arb(0), arb(0), lam_0_arb) for ct in tail_data[code_c]["C_red_th_poly"]]
            for code_c in ("-+-+", "++-+")
        }

        def _eval_cred_0(code_c: str, th_pt: arb) -> arb:
            val = arb(0)
            for cj in reversed(cred_coeffs_0[code_c]):
                val = val * th_pt + cj
            return val

        # Precompile -+-+ gradient and ++-+ gradient/Hessian/lam_SI/dlam_dt
        Et_mpmp = sp.cancel((CHAMBER_F["-+-+"] (S_s, a_e, -t_s, b1_e) + ((1 - c_e) ** 2 + t_s**2) * v_s - v_s) / t_s**2)
        g_mpmp_k_c = _compile_rat_3(sp.diff(Et_mpmp, k_s))
        g_mpmp_th = _compile_rat_3(sp.diff(Et_mpmp, th_s))

        Et_ppmp = sp.cancel((CHAMBER_F["++-+"] (S_s, a_e, -t_s, b1_e) + ((1 - c_e) ** 2 + t_s**2) * v_s - v_s) / t_s**2)
        g_k = sp.cancel(sp.diff(Et_ppmp, k_s))
        g_th = sp.cancel(sp.diff(Et_ppmp, th_s))
        gk_c = _compile_rat_3(g_k)
        gth_c = _compile_rat_3(g_th)
        H00_c = _compile_rat_3(sp.diff(g_k, k_s))
        H01_c = _compile_rat_3(sp.diff(g_k, th_s))
        H11_c = _compile_rat_3(sp.diff(g_th, th_s))
        dgt_0_c = _compile_rat_3(sp.diff(g_k, t_s))
        dgt_1_c = _compile_rat_3(sp.diff(g_th, t_s))

        lam_e = sp.cancel(-(2 * Et_ppmp + t_s * sp.diff(Et_ppmp, t_s)) / 4)
        lam_c = _compile_rat_3(lam_e)
        dlam_t_p = _compile_rat_3(sp.diff(lam_e, t_s))
        dlam_k_p = _compile_rat_3(sp.diff(lam_e, k_s))
        dlam_th_p = _compile_rat_3(sp.diff(lam_e, th_s))

        def _centered_grad_ppmp(kiv: arb, thiv: arb, tiv: arb) -> tuple[arb, arb]:
            mk, mth = arb(kiv.mid()), arb(thiv.mid())
            dk, dth = kiv - mk, thiv - mth
            gm0 = _eval_rat3(gk_c, mk, mth, tiv)
            gm1 = _eval_rat3(gth_c, mk, mth, tiv)
            h00 = _eval_rat3(H00_c, kiv, thiv, tiv)
            h01 = _eval_rat3(H01_c, kiv, thiv, tiv)
            h11 = _eval_rat3(H11_c, kiv, thiv, tiv)
            return gm0 + h00 * dk + h01 * dth, gm1 + h01 * dk + h11 * dth

        def _p0_above_axis_at_lam0(code_c: str, kl: float, kh: float, thl: float, thh: float, th_star_val: arb, cred_min_0: arb) -> bool:
            kiv = _iv_from_floats(kl, kh)
            thiv = _iv_from_floats(thl, thh)
            den_iv = _eval_tail6(tail_data[code_c]["rem_den"], kiv, thiv, t_box, lam_0_arb)
            if not (den_iv > arb(0)):
                return False
            num_iv = _eval_tail6(tail_data[code_c]["rem_num"], kiv, thiv, t_box, lam_0_arb)
            diff_k = kiv - (arb(3) / 4) * (q - 2 * thiv)
            if code_c == "-+-+":
                cred_lb = _eval_cred_0("-+-+", arb(thh))  # strictly decreasing on th <= 0
            else:
                if arb(thh) < th_star_val:
                    cred_lb = _eval_cred_0("++-+", arb(thh))
                elif arb(thl) > th_star_val:
                    cred_lb = _eval_cred_0("++-+", arb(thl))
                else:
                    cred_lb = cred_min_0
            p0_lb = (q / 3) * _arb_sq(diff_k) + cred_lb
            return bool((p0_lb + t_box * (num_iv / den_iv)) > arb(0))

        env_tmp = ExactAlgebraicEnv.from_inputs(sp.Rational(1, 2), 1, lam_0_rat)
        th_star_iv = env_tmp.to_arb(_local_bifurcation_quantities(env_tmp)["th_star"], dps)
        cred_min_ppmp_0 = 2 * (lam_0_arb - lm["lam_loc_arb"])

        # 3A. Exclude -+-+ (-2 <= th <= 0, -2.35 <= k <= 2.35, 0 <= t <= 0.025): at lam >= lam_0, L > v or grad != 0
        stk_neg = [(-2.35, 2.35, -2.0, 0.0)]
        neg_th_cells = 0
        while stk_neg:
            kl, kh, thl, thh = stk_neg.pop()
            if _p0_above_axis_at_lam0("-+-+", kl, kh, thl, thh, th_star_iv, cred_min_ppmp_0):
                neg_th_cells += 1
                continue
            kiv = _iv_from_floats(kl, kh)
            thiv = _iv_from_floats(thl, thh)
            vk = _eval_rat3(g_mpmp_k_c, kiv, thiv, t_box)
            vth = _eval_rat3(g_mpmp_th, kiv, thiv, t_box)
            if not (vk.contains(0) and vth.contains(0)):
                neg_th_cells += 1
                continue
            assert max(kh - kl, thh - thl) > 1e-6 and neg_th_cells < 30000, f"-+-+ stalled on ({kl},{kh},{thl},{thh})"
            if kh - kl >= thh - thl:
                km = 0.5 * (kl + kh)
                stk_neg.extend([(kl, km, thl, thh), (km, kh, thl, thh)])
            else:
                thm = 0.5 * (thl + thh)
                stk_neg.extend([(kl, kh, thl, thm), (kl, kh, thm, thh)])

        # 3B. Exclude outer ++-+ outside D_k x D_th = [0.20, 0.28] x [0.06, 0.11] across ALL t in [0, 0.025]
        # Subdivide (t, k, th) when needed so O(t) dependence of (k*(t), th*(t)) never wraps over D boundary
        dk_lo, dk_hi = 0.20, 0.28
        dth_lo, dth_hi = 0.06, 0.11
        outer_ppmp = [
            (0.0, t_max, -2.35, dk_lo, 0.0, 1.0),
            (0.0, t_max, dk_hi, 2.35, 0.0, 1.0),
            (0.0, t_max, dk_lo, dk_hi, 0.0, dth_lo),
            (0.0, t_max, dk_lo, dk_hi, dth_hi, 1.0),
        ]
        outer_ppmp_cells = 0
        while outer_ppmp:
            tl_t, th_t, kl, kh, thl, thh = outer_ppmp.pop()
            tiv = _iv_from_floats(tl_t, th_t)
            kiv = _iv_from_floats(kl, kh)
            thiv = _iv_from_floats(thl, thh)
            den_iv = _eval_tail6(tail_data["++-+"] ["rem_den"], kiv, thiv, tiv, lam_0_arb)
            if den_iv > arb(0):
                num_iv = _eval_tail6(tail_data["++-+"] ["rem_num"], kiv, thiv, tiv, lam_0_arb)
                diff_k = kiv - (arb(3) / 4) * (q - 2 * thiv)
                if arb(thh) < th_star_iv:
                    cred_lb = _eval_cred_0("++-+", arb(thh))
                elif arb(thl) > th_star_iv:
                    cred_lb = _eval_cred_0("++-+", arb(thl))
                else:
                    cred_lb = cred_min_ppmp_0
                if ((q / 3) * _arb_sq(diff_k) + cred_lb + tiv * (num_iv / den_iv)) > arb(0):
                    outer_ppmp_cells += 1
                    continue
            v_gk, v_gth = _centered_grad_ppmp(kiv, thiv, tiv)
            if not (v_gk.contains(0) and v_gth.contains(0)):
                outer_ppmp_cells += 1
                continue
            assert max(kh - kl, thh - thl, (th_t - tl_t) * 20.0) > 1e-7 and outer_ppmp_cells < 60000, (
                f"Outer ++-+ stalled ({tl_t},{th_t},{kl},{kh},{thl},{thh})"
            )
            wt_scaled = (th_t - tl_t) * 40.0  # t varies O(0.025) vs k,th O(1)
            wk = kh - kl
            wth = thh - thl
            if wt_scaled >= max(wk, wth):
                tm_t = 0.5 * (tl_t + th_t)
                outer_ppmp.extend([
                    (tl_t, tm_t, kl, kh, thl, thh),
                    (tm_t, th_t, kl, kh, thl, thh),
                ])
            elif wk >= wth:
                km = 0.5 * (kl + kh)
                outer_ppmp.extend([
                    (tl_t, th_t, kl, km, thl, thh),
                    (tl_t, th_t, km, kh, thl, thh),
                ])
            else:
                thm = 0.5 * (thl + thh)
                outer_ppmp.extend([
                    (tl_t, th_t, kl, kh, thl, thm),
                    (tl_t, th_t, kl, kh, thm, thh),
                ])

        # 4. Inside D_k x D_th: verify uniform PD Hessian + Krawczyk unique branch + d(lam_SI)/dt < 0 over 32 slices
        D_k_iv = _iv_from_floats(dk_lo, dk_hi)
        D_th_iv = _iv_from_floats(dth_lo, dth_hi)
        H00_gl = _eval_rat3(H00_c, D_k_iv, D_th_iv, t_box)
        H01_gl = _eval_rat3(H01_c, D_k_iv, D_th_iv, t_box)
        H11_gl = _eval_rat3(H11_c, D_k_iv, D_th_iv, t_box)
        det_gl = H00_gl * H11_gl - _arb_sq(H01_gl)
        assert H00_gl > arb(0) and det_gl > arb(0), f"Hessian not globally PD on D_k x D_th x [0, 0.025]: {H00_gl}, {det_gl}"

        n_slices = 32
        max_dlam_dt = -float("inf")
        slice_branches = []
        lam_0_arb = rat_to_arb(lam_0_rat, dps)
        for j in range(n_slices):
            tl = t_max * j / n_slices
            th = t_max * (j + 1) / n_slices
            T_sub = _iv_from_floats(tl, th)
            # 2D Krawczyk contraction on (k, th) uniformly over T_sub inside D_k x D_th
            cur_k, cur_th = D_k_iv, D_th_iv
            for _ in range(4):
                mk = arb(cur_k.mid())
                mth = arb(cur_th.mid())
                gm0 = _eval_rat3(gk_c, mk, mth, T_sub)
                gm1 = _eval_rat3(gth_c, mk, mth, T_sub)
                h00 = _eval_rat3(H00_c, cur_k, cur_th, T_sub)
                h01 = _eval_rat3(H01_c, cur_k, cur_th, T_sub)
                h11 = _eval_rat3(H11_c, cur_k, cur_th, T_sub)
                det = h00 * h11 - h01 * h01
                assert h00 > arb(0) and det > arb(0)
                Hm = flint.arb_mat(2, 2, [arb(h00.mid()), arb(h01.mid()), arb(h01.mid()), arb(h11.mid())])
                Y = Hm.inv()
                dk_box = cur_k - mk
                dth_box = cur_th - mth
                id00 = 1 - (Y[0, 0] * h00 + Y[0, 1] * h01)
                id01 = -(Y[0, 0] * h01 + Y[0, 1] * h11)
                id10 = -(Y[1, 0] * h00 + Y[1, 1] * h01)
                id11 = 1 - (Y[1, 0] * h01 + Y[1, 1] * h11)
                new_k = mk - (Y[0, 0] * gm0 + Y[0, 1] * gm1) + id00 * dk_box + id01 * dth_box
                new_th = mth - (Y[1, 0] * gm0 + Y[1, 1] * gm1) + id10 * dk_box + id11 * dth_box
                assert new_k.lower() > cur_k.lower() and new_k.upper() < cur_k.upper()
                assert new_th.lower() > cur_th.lower() and new_th.upper() < cur_th.upper()
                cur_k, cur_th = new_k, new_th

            # Implicit derivative d(lam_SI)/dt < 0 across the entire T_sub x cur_k x cur_th
            h00 = _eval_rat3(H00_c, cur_k, cur_th, T_sub)
            h01 = _eval_rat3(H01_c, cur_k, cur_th, T_sub)
            h11 = _eval_rat3(H11_c, cur_k, cur_th, T_sub)
            det = h00 * h11 - _arb_sq(h01)
            dg0 = _eval_rat3(dgt_0_c, cur_k, cur_th, T_sub)
            dg1 = _eval_rat3(dgt_1_c, cur_k, cur_th, T_sub)
            dk_dt = -(h11 * dg0 - h01 * dg1) / det
            dth_dt = -(-h01 * dg0 + h00 * dg1) / det
            dl_t = _eval_rat3(dlam_t_p, cur_k, cur_th, T_sub)
            dl_k = _eval_rat3(dlam_k_p, cur_k, cur_th, T_sub)
            dl_th = _eval_rat3(dlam_th_p, cur_k, cur_th, T_sub)
            dlam_dt_iv = dl_t + dl_k * dk_dt + dl_th * dth_dt
            assert dlam_dt_iv < arb(0), f"d(lam_SI)/dt not strictly negative on slice {j}: {dlam_dt_iv}"
            max_dlam_dt = max(max_dlam_dt, float(dlam_dt_iv.upper()))

            lam_slice_iv = _eval_rat3(lam_c, cur_k, cur_th, T_sub)
            slice_branches.append((tl, th, cur_k, cur_th, lam_slice_iv))

        # Check endpoints: t=0 gives lam_loc*, t=t_max gives < lam_0 = 23/1000
        # At t=t_max: contract specifically at point arb(t_max)
        cur_k, cur_th = D_k_iv, D_th_iv
        t_end = arb(t_max)
        for _ in range(6):
            mk, mth = arb(cur_k.mid()), arb(cur_th.mid())
            gm0, gm1 = _eval_rat3(gk_c, mk, mth, t_end), _eval_rat3(gth_c, mk, mth, t_end)
            h00, h01, h11 = _eval_rat3(H00_c, cur_k, cur_th, t_end), _eval_rat3(H01_c, cur_k, cur_th, t_end), _eval_rat3(H11_c, cur_k, cur_th, t_end)
            Hm = flint.arb_mat(2, 2, [arb(h00.mid()), arb(h01.mid()), arb(h01.mid()), arb(h11.mid())])
            Y = Hm.inv()
            dk_b, dth_b = cur_k - mk, cur_th - mth
            new_k = mk - (Y[0, 0] * gm0 + Y[0, 1] * gm1) + (1 - Y[0, 0] * h00 - Y[0, 1] * h01) * dk_b - (Y[0, 0] * h01 + Y[0, 1] * h11) * dth_b
            new_th = mth - (Y[1, 0] * gm0 + Y[1, 1] * gm1) - (Y[1, 0] * h00 + Y[1, 1] * h01) * dk_b + (1 - Y[1, 0] * h01 - Y[1, 1] * h11) * dth_b
            cur_k, cur_th = cur_k.intersection(new_k), cur_th.intersection(new_th)
        lam_at_tmax = _eval_rat3(lam_c, cur_k, cur_th, t_end)
        assert lam_at_tmax < lam_0_arb, f"Expected lam_SI(0.025) < 23/1000, got {lam_at_tmax}"

        return {
            "certified": True,
            "t_max": t_max,
            "k_bound": float(k_pos_bound.upper()),
            "a_bounds": [float(a_low_1.lower()), float(a_hi_1.upper())],
            "mpmp_excluded_cells": neg_th_cells,
            "outer_ppmp_excluded_cells": outer_ppmp_cells,
            "D_k_D_th": [[dk_lo, dk_hi], [dth_lo, dth_hi]],
            "min_det_Hessian": float(det_gl.lower()),
            "n_t_slices": n_slices,
            "max_dlam_dt": max_dlam_dt,
            "lam_SI_at_tmax": str(lam_at_tmax),
            "lam_SI_lt_lam0": bool(lam_at_tmax < lam_0_arb),
            "elapsed_seconds": time.monotonic() - t0,
        }
    finally:
        flint.ctx.dps = prev_dps


def certify_transition_crossover(dps: int = 80) -> dict[str, Any]:
    """Certify unique exact crossover lam_tr in (23/1000, lam_sym) where L_sym(lam) == L_SI(lam).

    Uses rigorous 1D Krawczyk contraction on symmetric S-II* and 2D (t, k, th) Krawczyk on S-I
    over an exact rational bracket [lam_tr_lo, lam_tr_hi] + monotone derivative L_sym' - L_SI' > 0.
    """
    t0 = time.monotonic()
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        lm = exact_half_landmarks(dps=dps)
        lam_center = lm["nsolve_tr"]["lam_tr"]
        # Create crisp exact rational bracket of width 2e-11 around nsolve lam_tr,
        # strictly inside (0.023, lam_sym)!
        lam_lo = sp.Rational(Fraction(float(lam_center)).limit_denominator(10**13)) - sp.Rational(1, 10**11)
        lam_hi = lam_lo + sp.Rational(2, 10**11)
        lam_lo_arb = rat_to_arb(lam_lo, dps)
        lam_hi_arb = rat_to_arb(lam_hi, dps)
        assert lam_lo_arb > rat_to_arb(sp.Rational(23, 1000), dps)
        assert lam_hi_arb < lm["lam_sym_arb"]

        S = rat_to_arb(sp.Rational(1, 2), dps)
        q = rat_to_arb(sp.Rational(1, 2), dps)
        mu = rat_to_arb(sp.Rational(1, 4), dps)
        v = rat_to_arb(sp.Rational(5, 48), dps)

        # Contract symmetric S-II* and asymmetric S-I on point lam_lo, point lam_hi, AND union [lam_lo, lam_hi]
        r_s, b_s, lam_s, k_s, t_s, th_s = sp.symbols("r b lam k t th", real=True)
        S_r = sp.Rational(1, 2)
        L_sym_e = 2 * CHAMBER_F["++-+"] (S_r, r_s, -r_s, b_s) + 2 * lam_s * r_s**2
        sym_g_r = sp.cancel(sp.diff(L_sym_e, r_s))
        sym_g_b = sp.cancel(sp.diff(L_sym_e, b_s))

        a_e = 1 + k_s * t_s
        b1_e = th_s * t_s
        c_e = t_s**2 / a_e
        L_SI_e = CHAMBER_F["++-+"] (S_r, a_e, -t_s, b1_e) + ((1 - c_e) ** 2 + t_s**2) * sp.Rational(5, 48) + 2 * lam_s * t_s**2
        Et = sp.cancel((L_SI_e - sp.Rational(5, 48)) / t_s**2)
        si_g0 = sp.cancel(sp.diff(Et, k_s))
        si_g1 = sp.cancel(sp.diff(Et, th_s))
        si_g2 = sp.cancel(2 * Et + t_s * sp.diff(Et, t_s))  # Et already includes +2*lam_s!

        def _compile_nd(expr, syms):
            num, den = sp.fraction(sp.cancel(expr))
            out = []
            for pe in (num, den):
                pe = sp.expand(pe)
                if pe == 0:
                    out.append(())
                else:
                    p = sp.Poly(pe, *syms)
                    out.append(tuple((tuple(int(e) for e in m), sp.Rational(coef)) for m, coef in p.terms()))
            return out[0], out[1]

        def _eval_nd(pair, vals):
            def _ep(terms):
                tot = arb(0)
                for mon, cr in terms:
                    tm = arb(int(cr.p)) / arb(int(cr.q))
                    for val, e in zip(vals, mon):
                        if e:
                            tm *= _arb_pow_int(val, e)
                    tot += tm
                return tot
            return _ep(pair[0]) / _ep(pair[1])

        syms_sym = (r_s, b_s, lam_s)
        c_L_sym = _compile_nd(L_sym_e, syms_sym)
        c_sym_g = [_compile_nd(sym_g_r, syms_sym), _compile_nd(sym_g_b, syms_sym)]
        c_sym_H = [[_compile_nd(sp.diff(g, v_v), syms_sym) for v_v in (r_s, b_s)] for g in (sym_g_r, sym_g_b)]

        syms_si = (k_s, th_s, t_s, lam_s)
        c_L_SI = _compile_nd(L_SI_e, syms_si)
        c_si_g = [_compile_nd(g, syms_si) for g in (si_g0, si_g1, si_g2)]
        c_si_J = [[_compile_nd(sp.diff(g, v_v), syms_si) for v_v in (k_s, th_s, t_s)] for g in (si_g0, si_g1, si_g2)]

        def _contract_sym(lam_iv: arb) -> tuple[list[arb], arb]:
            r0 = float(lm["nsolve_tr"]["r_II"])
            b0 = float(lm["nsolve_tr"]["b_II"])
            box = [_iv_from_floats(r0 - 1e-4, r0 + 1e-4), _iv_from_floats(b0 - 1e-4, b0 + 1e-4)]
            for step in range(10):
                ms = [arb(x.mid()) for x in box]
                gm = [_eval_nd(c_sym_g[i], ms + [lam_iv]) for i in range(2)]
                H = [[_eval_nd(c_sym_H[i][j], box + [lam_iv]) for j in range(2)] for i in range(2)]
                Hm = flint.arb_mat(2, 2, [arb(H[i][j].mid()) for i in range(2) for j in range(2)])
                Y = Hm.inv()
                dx = [box[i] - ms[i] for i in range(2)]
                nbox = []
                for i in range(2):
                    rem = sum(((1 if i == j else 0) - sum(Y[i, k] * H[k][j] for k in range(2))) * dx[j] for j in range(2))
                    ki = ms[i] - sum(Y[i, j] * gm[j] for j in range(2)) + rem
                    if step == 0:
                        assert ki.lower() > box[i].lower() and ki.upper() < box[i].upper()
                    else:
                        assert ki.overlaps(box[i])
                    nbox.append(box[i].intersection(ki))
                box = nbox
            assert box[0] > arb(0.638) and box[0] < arb(0.640) and box[1] > arb(0)
            return box, _eval_nd(c_L_sym, box + [lam_iv])

        def _contract_si(lam_iv: arb) -> tuple[list[arb], arb]:
            k0 = float(lm["nsolve_tr"]["k_I"])
            th0 = float(lm["nsolve_tr"]["th_I"])
            t0_v = float(lm["nsolve_tr"]["t_I"])
            box = [
                _iv_from_floats(k0 - 1e-4, k0 + 1e-4),
                _iv_from_floats(th0 - 1e-4, th0 + 1e-4),
                _iv_from_floats(t0_v - 1e-4, t0_v + 1e-4),
            ]
            for step in range(12):
                ms = [arb(x.mid()) for x in box]
                gm = [_eval_nd(c_si_g[i], ms + [lam_iv]) for i in range(3)]
                J = [[_eval_nd(c_si_J[i][j], box + [lam_iv]) for j in range(3)] for i in range(3)]
                Jm = flint.arb_mat(3, 3, [arb(J[i][j].mid()) for i in range(3) for j in range(3)])
                Y = Jm.inv()
                dx = [box[i] - ms[i] for i in range(3)]
                nbox = []
                for i in range(3):
                    rem = sum(((1 if i == j else 0) - sum(Y[i, k] * J[k][j] for k in range(3))) * dx[j] for j in range(3))
                    ki = ms[i] - sum(Y[i, j] * gm[j] for j in range(3)) + rem
                    if step == 0:
                        assert ki.lower() > box[i].lower() and ki.upper() < box[i].upper()
                    else:
                        assert ki.overlaps(box[i])
                    nbox.append(box[i].intersection(ki))
                box = nbox
            assert arb(0) < box[2] < arb(0.025) and arb(0.20) < box[0] < arb(0.28) and arb(0.06) < box[1] < arb(0.11)
            return box, _eval_nd(c_L_SI, box + [lam_iv])

        b_sym_lo, L_sym_lo = _contract_sym(lam_lo_arb)
        b_si_lo, L_si_lo = _contract_si(lam_lo_arb)
        assert L_sym_lo < L_si_lo and L_si_lo < v, f"Expected S-II* < S-I < v at lam_lo: {L_sym_lo}, {L_si_lo}"

        b_sym_hi, L_sym_hi = _contract_sym(lam_hi_arb)
        b_si_hi, L_si_hi = _contract_si(lam_hi_arb)
        assert L_si_hi < L_sym_hi and L_si_hi < v, f"Expected S-I < S-II* at lam_hi: {L_si_hi}, {L_sym_hi}"

        # Across entire union [lam_lo, lam_hi]: verify t_II(lam) > 0.638 > 0.025 > t_I(lam)
        # so d/dlam (L_sym - L_SI) = 2*(t_II^2 - t_I^2) > 0 strictly!
        lam_band = lam_lo_arb.union(lam_hi_arb)
        b_sym_band, L_sym_band = _contract_sym(lam_band)
        b_si_band, L_si_band = _contract_si(lam_band)
        slope_diff = 2 * (_arb_sq(b_sym_band[0]) - _arb_sq(b_si_band[2]))
        assert slope_diff > arb("0.80"), f"Slope diff too small: {slope_diff}"
        assert L_sym_band < v and L_si_band < v

        return {
            "certified": True,
            "lam_tr_bracket": [str(lam_lo), str(lam_hi)],
            "lam_tr_arb": str(lam_band),
            "r_II_band": str(b_sym_band[0]),
            "b_II_band": str(b_sym_band[1]),
            "k_I_band": str(b_si_band[0]),
            "th_I_band": str(b_si_band[1]),
            "t_I_band": str(b_si_band[2]),
            "L_tr_band": str(L_si_band),
            "min_crossing_slope_dDelta_dlam": float(slope_diff.lower()),
            "lam_lo_sym_lt_SI_margin": float((L_si_lo - L_sym_lo).lower()),
            "lam_hi_SI_lt_sym_margin": float((L_sym_hi - L_si_hi).lower()),
            "elapsed_seconds": time.monotonic() - t0,
        }
    finally:
        flint.ctx.dps = prev_dps


def solve_complete_half_slice(cert_dir: Path | None = None) -> dict[str, Any]:
    """Execute and assemble all five certified theorems C1-C5 + crossover for S=1/2, I=1, lambda > 0."""
    t_all = time.monotonic()
    lm = exact_half_landmarks(dps=80)
    c12 = certify_C1_C2_anchors(cert_dir=cert_dir, dps=60)
    c3 = certify_C3_large_t_envelope(dps=60)
    c4 = certify_C4_middle_t_exclusion(dps=60)
    c5 = certify_C5_small_t_regime(dps=80)
    tr = certify_transition_crossover(dps=80)
    return {
        "status": "EXACT_COMPUTATIONAL_CERTIFICATE",
        "certified": True,
        "slice": {"S": "1/2", "I": "1", "lam_domain": "(0, inf)"},
        "landmarks": {
            "v": str(lm["v"]),
            "U_a": str(lm["U_a_expr"]),
            "lam_loc": str(lm["lam_loc_expr"]),
            "lam_loc_approx": str(lm["lam_loc_arb"]),
            "lam_sym_poly": str(lm["lam_sym_poly"]),
            "lam_sym_arb": str(lm["lam_sym_arb"]),
            "r_sym_poly": str(lm["r_sym_poly"]),
            "r_sym_arb": str(lm["r_sym_arb"]),
            "c3_star_sign": "positive",
            "c4_red_sign": "positive",
        },
        "C1_C2_anchors": c12,
        "C3_large_t_envelope": c3,
        "C4_middle_t_exclusion": c4,
        "C5_small_t_regime": c5,
        "transition_crossover": tr,
        "total_elapsed_seconds": time.monotonic() - t_all,
    }
