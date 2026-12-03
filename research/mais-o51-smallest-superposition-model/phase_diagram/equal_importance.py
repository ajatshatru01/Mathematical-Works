"""Milestone 3.3 (Milestone C): Certified Equal-Importance (I = 1) Phase Diagram for S in (0, 1), lam > 0.

Provides:
1. Exact analytic I=1 small-t local bifurcation law: th*(S), lam_loc*(S, 1), c3*(S, 1), c4_red(S, 1),
   the exact degree-6 minimal polynomial for tricritical S_tri, and panel certification of c3* sign across S in (0, 1).
2. Certified rational brackets and Arb Krawczyk uniqueness/crossing proofs for all I=1 landmarks:
   0 < S_tri < S_1 < S_2 < S_* < S_A < S_B < S_pitch < 1:
   - S_tri: tricritical point c3*(S, 1) = 0, c4_red > 0.
   - S_1: lam=0 asymmetric (++++, ++-+) hitting interface b1 = t into asym S-II (++-+, ++-+).
   - S_2: lam=0 coexistence between asym S-II (++-+, ++-+) and symmetric S-II* (r=1).
   - S_*: triple point where S-II* <-> asym coexistence hits interface b1 = t (separating 3-phase
          S-II* -> asym S-II -> S-I slices in (S_2, S_*) from direct S-II* -> S-I in (S_*, S_A)).
   - S_A: lam_sym(S) = lam_loc*(S, 1) (switch from continuous S-I to first-order S-II* disappearance).
   - S_B: lam_III(S) = lam_sym(S) (first-order preemption of S-II* by asymmetric S-III (++--, ++-+)).
   - S_pitch: psi''(0) = 0 along S-II* at lam_sym(S), verifying S_B < S_pitch strictly.
3. Certified Krawczyk panel continuations of lam_sym(S), lam_III(S), and subcritical fold at S=1/10.
4. Complete unrestricted global-solver anchor suite spanning all seven S-regimes with independent
   unified_loss certificate replays.
"""
from __future__ import annotations

from functools import lru_cache
import json
from pathlib import Path
import sys
import time
from typing import Any, Callable

import flint
from flint import arb
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "solver"))
sys.path.insert(0, str(ROOT / "experiments"))

from algebraic_core import ExactAlgebraicEnv, rat_to_arb
from chamber_kernels import CHAMBER_F, CHAMBER_GRAD, CHAMBER_HESS
from certified_global import (
    _arb_pow_int,
    _arb_sq,
    _iv_from_floats,
    _local_bifurcation_quantities,
    solve_certified,
)


def _compile_nd(expr: sp.Expr, syms: tuple[sp.Symbol, ...]) -> tuple[tuple, tuple]:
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


def _eval_nd(pair: tuple[tuple, tuple], vals: tuple[arb, ...] | list[arb]) -> arb:
    def _ep(terms: tuple) -> arb:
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
        raise ZeroDivisionError("Zero denominator in rational evaluation")
    return _ep(pair[0]) / den


@lru_cache(maxsize=1)
def _compiled_S_derivs() -> dict[str, dict[str, tuple]]:
    """Precompile exact d/dS of F and grad F in chambers ++++, ++-+, ++-- (fast 4-var compilation)."""
    S_s, a_s, z_s, b_s = sp.symbols("S a z b", real=True)
    syms4 = (S_s, a_s, z_s, b_s)
    out: dict[str, dict[str, tuple]] = {}
    for code in ("++++", "++-+", "++--"):
        Fe = CHAMBER_F[code](S_s, a_s, z_s, b_s)
        ge = [g(S_s, a_s, z_s, b_s) for g in CHAMBER_GRAD[code]]
        out[code] = {
            "dS_F": _compile_nd(sp.diff(Fe, S_s), syms4),
            "dS_Fa": _compile_nd(sp.diff(ge[0], S_s), syms4),
            "dS_Fz": _compile_nd(sp.diff(ge[1], S_s), syms4),
            "dS_Fb": _compile_nd(sp.diff(ge[2], S_s), syms4),
        }
    return out


def _feature_jet(
    code: str,
    S: arb,
    t: arb,
    r: arb,
    b: arb,
    r_inv: bool = False,
) -> dict[str, arb]:
    """Evaluate F and all first/second partial derivatives of F_S(a(t,r), -t, b) w.r.t. (t, r, b, S)."""
    ds = _compiled_S_derivs()[code]
    r2 = _arb_sq(r)
    a = (t / r) if r_inv else (t * r)
    z = -t
    da_dt = (1 / r) if r_inv else r
    da_dr = (-t / r2) if r_inv else t
    d2a_dtdr = (-1 / r2) if r_inv else arb(1)
    d2a_dr2 = (2 * t / (r2 * r)) if r_inv else arb(0)

    F = CHAMBER_F[code](S, a, z, b)
    Fa, Fz, Fb = [g(S, a, z, b) for g in CHAMBER_GRAD[code]]
    Faa, Faz, Fab, Fzz, Fzb, Fbb = CHAMBER_HESS[code](S, a, z, b)

    Ft = da_dt * Fa - Fz
    Fr = da_dr * Fa
    dS_F = _eval_nd(ds["dS_F"], (S, a, z, b))
    dS_Fa = _eval_nd(ds["dS_Fa"], (S, a, z, b))
    dS_Fz = _eval_nd(ds["dS_Fz"], (S, a, z, b))
    dS_Fb = _eval_nd(ds["dS_Fb"], (S, a, z, b))

    Ftt = _arb_sq(da_dt) * Faa - 2 * da_dt * Faz + Fzz
    Ftr = d2a_dtdr * Fa + da_dt * da_dr * Faa - da_dr * Faz
    Ftb = da_dt * Fab - Fzb
    Frr = d2a_dr2 * Fa + _arb_sq(da_dr) * Faa
    Frb = da_dr * Fab
    FtS = da_dt * dS_Fa - dS_Fz
    FrS = da_dr * dS_Fa

    return {
        "F": F,
        "Ft": Ft,
        "Fr": Fr,
        "Fb": Fb,
        "FS": dS_F,
        "Ftt": Ftt,
        "Ftr": Ftr,
        "Ftb": Ftb,
        "Frr": Frr,
        "Frb": Frb,
        "Fbb": Fbb,
        "FtS": FtS,
        "FrS": FrS,
        "FbS": dS_Fb,
        "Fa": Fa,
        "Faa": Faa,
        "Fab": Fab,
    }


def _v_and_dv(S: arb) -> tuple[arb, arb]:
    q = 1 - S
    return q / 3 - _arb_sq(q) / 4, -arb(1) / 3 + q / 2


def _lam_loc_I1_arb(S_iv: arb) -> arb:
    """Exact Arb evaluation of lam_loc*(S, 1), safe uniformly across S in [0, 1)."""
    S2 = _arb_sq(S_iv)
    S3 = S2 * S_iv
    S4 = _arb_sq(S2)
    rad = 12 * S4 + 4 * S3 - 3 * S2 + 2 * S_iv + 1
    den = 4 * S2 - S_iv + 1 + rad.sqrt()
    th = _arb_sq(1 - S_iv) / den
    th2 = _arb_sq(th)
    th3 = th2 * th
    c2_num = (
        9 * S3
        - 16 * S2 * th3
        + 48 * S2 * th2
        - 12 * S2 * th
        + S2
        + 16 * S_iv * th3
        - 12 * S_iv * th2
        + 24 * S_iv * th
        - 13 * S_iv
        + 12 * th2
        - 12 * th
        + 3
    )
    return -c2_num / 96


def _arb_krawczyk_fn(
    eval_fn: Callable[[list[arb]], tuple[list[arb], list[list[arb]]]],
    init_guess: list[float],
    box_rad: float = 1e-4,
    newton_iters: int = 8,
    krawczyk_iters: int = 8,
    require_strict_first: bool = True,
) -> list[arb]:
    """Refine init_guess by pure-Arb point Newton, then certify unique zero inside box via Krawczyk."""
    n = len(init_guess)
    pt = [arb(str(x)) for x in init_guess]
    for _ in range(newton_iters):
        mids = [arb(x.mid()) for x in pt]
        gv, Jv = eval_fn(mids)
        Jm = flint.arb_mat(n, n, [arb(arb(Jv[i][j]).mid()) for i in range(n) for j in range(n)])
        Y = Jm.inv()
        pt = [mids[i] - sum(Y[i, j] * gv[j] for j in range(n)) for i in range(n)]

    cur = [_iv_from_floats(float(pt[i].mid()) - box_rad, float(pt[i].mid()) + box_rad) for i in range(n)]
    for step in range(krawczyk_iters):
        ms = [arb(x.mid()) for x in cur]
        gm, _ = eval_fn(ms)
        _, J = eval_fn(cur)
        Jm = flint.arb_mat(n, n, [arb(arb(J[i][j]).mid()) for i in range(n) for j in range(n)])
        Y = Jm.inv()
        dx = [cur[i] - ms[i] for i in range(n)]
        nbox = []
        for i in range(n):
            rem = arb(0)
            for j in range(n):
                id_ij = (arb(1) if i == j else arb(0)) - sum(Y[i, k] * J[k][j] for k in range(n))
                rem += id_ij * dx[j]
            ki = ms[i] - sum(Y[i, j] * gm[j] for j in range(n)) + rem
            if step == 0 and require_strict_first:
                assert ki.lower() > cur[i].lower() and ki.upper() < cur[i].upper(), (
                    f"Krawczyk did not contract on coord {i}: ki={ki} vs cur={cur[i]}"
                )
            else:
                assert ki.overlaps(cur[i]), f"Krawczyk lost overlap on coord {i}: ki={ki} vs cur={cur[i]}"
            nbox.append(cur[i].intersection(ki))
        cur = nbox
    return cur


def _asym_stat_value_fixed(c1: str, c2: str, S_iv: arb, lam_iv: arb, seed4: list[float], w: float = 2e-4):
    """Contract 4D asymmetric stationarity (t, r, b1, b2) at fixed (S_iv, lam_iv) and return (box, L_iv)."""
    def _eval(x: list[arb]):
        t, r, b1, b2 = x
        j1 = _feature_jet(c1, S_iv, t, r, b1, r_inv=False)
        j2 = _feature_jet(c2, S_iv, t, r, b2, r_inv=True)
        g = [
            j1["Ft"] + j2["Ft"] + 4 * lam_iv * t,
            j1["Fr"] + j2["Fr"],
            j1["Fb"],
            j2["Fb"],
        ]
        J = [
            [j1["Ftt"] + j2["Ftt"] + 4 * lam_iv, j1["Ftr"] + j2["Ftr"], j1["Ftb"], j2["Ftb"]],
            [j1["Ftr"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j1["Frb"], j2["Frb"]],
            [j1["Ftb"], j1["Frb"], j1["Fbb"], arb(0)],
            [j2["Ftb"], j2["Frb"], arb(0), j2["Fbb"]],
        ]
        return g, J

    bx = _arb_krawczyk_fn(_eval, seed4, box_rad=w)
    t, r, b1, b2 = bx
    L_val = CHAMBER_F[c1](S_iv, t * r, -t, b1) + CHAMBER_F[c2](S_iv, t / r, -t, b2) + 2 * lam_iv * _arb_sq(t)
    return bx, L_val


def _sym_stat_value_fixed(S_iv: arb, lam_iv: arb, seed2: list[float], w: float = 2e-4):
    """Contract 2D symmetric S-II* stationarity (t, b) in ++-+ at fixed (S_iv, lam_iv) and return (box, L_iv)."""
    def _eval(x: list[arb]):
        t, b = x
        j = _feature_jet("++-+", S_iv, t, arb(1), b, r_inv=False)
        # L_sym = 2*F(t, -t, b) + 2*lam*t^2 => dL/dt = 2*Ft + 4*lam*t
        g = [2 * j["Ft"] + 4 * lam_iv * t, 2 * j["Fb"]]
        J = [[2 * j["Ftt"] + 4 * lam_iv, 2 * j["Ftb"]], [2 * j["Ftb"], 2 * j["Fbb"]]]
        return g, J

    bx = _arb_krawczyk_fn(_eval, seed2, box_rad=w)
    t, b = bx
    L_val = 2 * CHAMBER_F["++-+"] (S_iv, t, -t, b) + 2 * lam_iv * _arb_sq(t)
    return bx, L_val


def _sym_threshold_fixed_S(S_iv: arb, seed3: list[float], w: float = 2e-4) -> list[arb]:
    """Contract 3D symmetric axis-coexistence (lam_sym, t_sym, b_sym) for fixed S_iv."""
    v_iv, _ = _v_and_dv(S_iv)

    def _eval(x: list[arb]):
        lam, t, b = x
        j = _feature_jet("++-+", S_iv, t, arb(1), b, r_inv=False)
        g = [
            2 * j["Ft"] + 4 * lam * t,
            2 * j["Fb"],
            2 * j["F"] + 2 * lam * _arb_sq(t) - v_iv,
        ]
        J = [
            [4 * t, 2 * j["Ftt"] + 4 * lam, 2 * j["Ftb"]],
            [arb(0), 2 * j["Ftb"], 2 * j["Fbb"]],
            [2 * _arb_sq(t), 2 * j["Ft"] + 4 * lam * t, 2 * j["Fb"]],
        ]
        return g, J

    return _arb_krawczyk_fn(_eval, seed3, box_rad=w)


def _asym_threshold_fixed_S(c1: str, c2: str, S_iv: arb, seed5: list[float], w: float = 2e-4) -> list[arb]:
    """Contract 5D asymmetric axis-coexistence (lam, t, r, b1, b2) at fixed S_iv."""
    v_iv, _ = _v_and_dv(S_iv)

    def _eval(x: list[arb]):
        lam, t, r, b1, b2 = x
        j1 = _feature_jet(c1, S_iv, t, r, b1, r_inv=False)
        j2 = _feature_jet(c2, S_iv, t, r, b2, r_inv=True)
        gt = j1["Ft"] + j2["Ft"] + 4 * lam * t
        gr = j1["Fr"] + j2["Fr"]
        gb1 = j1["Fb"]
        gb2 = j2["Fb"]
        gval = j1["F"] + j2["F"] + 2 * lam * _arb_sq(t) - v_iv
        g = [gt, gr, gb1, gb2, gval]
        J = [
            [4 * t, j1["Ftt"] + j2["Ftt"] + 4 * lam, j1["Ftr"] + j2["Ftr"], j1["Ftb"], j2["Ftb"]],
            [arb(0), j1["Ftr"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j1["Frb"], j2["Frb"]],
            [arb(0), j1["Ftb"], j1["Frb"], j1["Fbb"], arb(0)],
            [arb(0), j2["Ftb"], j2["Frb"], arb(0), j2["Fbb"]],
            [2 * _arb_sq(t), gt, gr, gb1, gb2],
        ]
        return g, J

    return _arb_krawczyk_fn(_eval, seed5, box_rad=w)


def exact_I1_small_t_law(dps: int = 80) -> dict[str, Any]:
    """Derive exact I=1 small-t law (th*, lam_loc*, c3*) and certify S_tri + c3* sign across (0, 1)."""
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        S_s, k_s, th_s, t_s = sp.symbols("S k th t", positive=True)
        q_s = 1 - S_s
        v_s = q_s / 3 - q_s**2 / 4
        Et_s = sp.cancel(
            (CHAMBER_F["++-+"] (S_s, 1 + k_s * t_s, -t_s, th_s * t_s) + ((1 - t_s**2 / (1 + k_s * t_s)) ** 2 + t_s**2) * v_s - v_s)
            / t_s**2
        )
        P0 = sp.expand(Et_s.subs(t_s, 0))
        k_opt = sp.solve(sp.diff(P0, k_s), k_s)[0]
        c2_th = sp.factor(P0.subs(k_s, k_opt))

        rad = 12 * S_s**4 + 4 * S_s**3 - 3 * S_s**2 + 2 * S_s + 1
        th_star_expr = (1 - S_s) ** 2 / (4 * S_s**2 - S_s + 1 + sp.sqrt(rad))
        dc2_dth_poly = sp.Poly(sp.fraction(sp.cancel(sp.diff(c2_th, th_s)))[0], th_s)
        assert sp.simplify(dc2_dth_poly.as_expr().subs(th_s, th_star_expr)) == 0
        env_half = ExactAlgebraicEnv.from_inputs(sp.Rational(1, 2), 1, sp.Rational(1, 100))
        loc_half = _local_bifurcation_quantities(env_half, include_c4=True)
        lam_loc_expr = sp.simplify(-c2_th.subs(th_s, th_star_expr) / 2)
        assert sp.simplify(lam_loc_expr.subs(S_s, sp.Rational(1, 2)) - loc_half["lam_loc"]) == 0
        assert _lam_loc_I1_arb(arb(1) / 2).overlaps(env_half.to_arb(loc_half["lam_loc"], dps))

        # Keep th_s as a pure symbol! (Zero u_s rational substitution blowup!)
        # Note Et_s denominator at t_s=0 is nonzero (1 + k*0 = 1), so differentiate then subs(t_s, 0)
        dEt_dt0_raw = sp.diff(Et_s, t_s).subs(t_s, 0)
        c3_Sth = sp.cancel(dEt_dt0_raw.subs(k_s, k_opt))
        c3_num_th, c3_den_th = sp.fraction(c3_Sth)
        res_tri = sp.Poly(sp.resultant(sp.Poly(c3_num_th, th_s), dc2_dth_poly, th_s), S_s, domain=sp.QQ)
        s_tri_poly = None
        s_tri_root = None
        for fac, _ in sp.factor_list(res_tri.as_expr(), S_s)[1]:
            if sp.degree(fac, S_s) <= 0:
                continue
            fp = sp.Poly(fac, S_s, domain=sp.QQ)
            for rt in fp.real_roots():
                vf = float(rt.evalf())
                if 0.10 < vf < 0.20:
                    s_tri_poly = fp
                    s_tri_root = rt
                    break
            if s_tri_root is not None:
                break
        assert s_tri_poly is not None and s_tri_root is not None

        # Isolate s_tri_arb directly in FLINT
        s_tri_qq = sp.Poly(sp.primitive(s_tri_poly.as_expr())[1], S_s, domain=sp.ZZ)
        s_tri_roots_arb = [
            rt[0].real
            for rt in flint.fmpz_poly([int(c) for c in reversed(s_tri_qq.all_coeffs())]).complex_roots()
            if abs(rt[0].imag) < arb("1e-50") and 0.10 < float(rt[0].real.mid()) < 0.20
        ]
        assert len(s_tri_roots_arb) == 1
        s_tri_arb = s_tri_roots_arb[0]

        def _th_star_arb(Siv: arb) -> arb:
            S2 = _arb_sq(Siv)
            S3 = S2 * Siv
            S4 = _arb_sq(S2)
            rad_iv = 12 * S4 + 4 * S3 - 3 * S2 + 2 * Siv + 1
            return _arb_sq(1 - Siv) / (4 * S2 - Siv + 1 + rad_iv.sqrt())

        th_tri_arb = _th_star_arb(s_tri_arb)
        c3_num_nd = _compile_nd(c3_num_th, (S_s, th_s))
        c3_den_nd = _compile_nd(c3_den_th, (S_s, th_s))
        c3_at_tri_arb = _eval_nd(c3_num_nd, [s_tri_arb, th_tri_arb]) / _eval_nd(c3_den_nd, [s_tri_arb, th_tri_arb])
        assert c3_at_tri_arb.contains(0), f"c3* did not contain 0 at S_tri: {c3_at_tri_arb}"

        # Symbolic c4_red(S, th) compiled in (S_s, th_s) directly (instant!)
        gk0 = sp.cancel(sp.diff(Et_s, k_s).subs(t_s, 0))
        gth0 = sp.cancel(sp.diff(Et_s, th_s).subs(t_s, 0))
        H00_st = sp.cancel(sp.diff(gk0, k_s).subs(k_s, k_opt))
        H01_st = sp.cancel(sp.diff(gk0, th_s).subs(k_s, k_opt))
        H11_st = sp.cancel(sp.diff(gth0, th_s).subs(k_s, k_opt))
        gt_k_st = sp.cancel(sp.diff(Et_s, k_s, t_s).subs(t_s, 0).subs(k_s, k_opt))
        gt_th_st = sp.cancel(sp.diff(Et_s, th_s, t_s).subs(t_s, 0).subs(k_s, k_opt))
        Et_tt_st = sp.cancel(sp.diff(Et_s, t_s, 2).subs(t_s, 0).subs(k_s, k_opt))
        detH_st = sp.cancel(H00_st * H11_st - H01_st**2)
        schur_st = sp.cancel((H11_st * gt_k_st**2 - 2 * H01_st * gt_k_st * gt_th_st + H00_st * gt_th_st**2) / detH_st)
        c4_red_st = sp.cancel((Et_tt_st - schur_st) / 2)
        c4_num_nd = _compile_nd(c4_red_st, (S_s, th_s))
        c4_tri_arb = _eval_nd(c4_num_nd, [s_tri_arb, th_tri_arb])
        assert c4_tri_arb > arb(0), f"c4_red not positive at S_tri: {c4_tri_arb}"
        assert float(s_tri_arb.lower()) > 0.1335545 and float(s_tri_arb.upper()) < 0.1335546
        s_tri_lo = 0.1335545
        s_tri_hi = 0.1335546

        c3_dS_nd = _compile_nd(sp.diff(c3_num_th, S_s), (S_s, th_s))
        c3_dth_nd = _compile_nd(sp.diff(c3_num_th, th_s), (S_s, th_s))

        def _check_c3_sign(a_pt: float, b_pt: float, want_sign: int, n_sub: int) -> None:
            stk = [(a_pt + (b_pt - a_pt) * j / n_sub, a_pt + (b_pt - a_pt) * (j + 1) / n_sub) for j in range(n_sub)]
            cells = 0
            while stk:
                sl, sh = stk.pop()
                Siv = _iv_from_floats(sl, sh)
                thiv = _th_star_arb(Siv)
                mS, mth = arb(Siv.mid()), arb(thiv.mid())
                c_m = _eval_nd(c3_num_nd, [mS, mth])
                dS = _eval_nd(c3_dS_nd, [Siv, thiv])
                dth = _eval_nd(c3_dth_nd, [Siv, thiv])
                val = (c_m + dS * (Siv - mS) + dth * (thiv - mth)) / _eval_nd(c3_den_nd, [Siv, thiv])
                ok = (val < arb(0)) if want_sign < 0 else (val > arb(0))
                if ok:
                    cells += 1
                    continue
                assert (sh - sl) > 1e-8 and cells < 10000, f"c3* sign check stalled on [{sl},{sh}]: {val}"
                sm = 0.5 * (sl + sh)
                stk.extend([(sl, sm), (sm, sh)])

        c3_at_0 = sp.simplify(c3_Sth.subs({S_s: 0, th_s: sp.Rational(1, 2)}))
        assert c3_at_0 < 0
        _check_c3_sign(0.0, s_tri_lo, -1, 32)
        _check_c3_sign(s_tri_hi, 0.9999, +1, 64)

        return {
            "certified": True,
            "S_tri_root": s_tri_root,
            "S_tri_poly": str(s_tri_poly.as_expr()),
            "S_tri_poly_deg": int(s_tri_poly.degree()),
            "S_tri_arb_val": s_tri_arb,
            "S_tri_arb": str(s_tri_arb),
            "c3_at_0": str(c3_at_0),
            "c4_red_at_S_tri_arb": str(c4_tri_arb),
            "lam_loc_at_S_tri_arb": str(_lam_loc_I1_arb(s_tri_arb)),
            "c3_negative_below_S_tri": True,
            "c3_positive_above_S_tri": True,
        }
    finally:
        flint.ctx.dps = prev_dps


def certify_I1_landmarks(dps: int = 80) -> dict[str, Any]:
    """Certify exact rational brackets + native-Arb Krawczyk contractions + strict crossing signs for all 7 landmarks."""
    t0 = time.monotonic()
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        law = exact_I1_small_t_law(dps=dps)

        def _rat_bracket(pt: arb, half_w: sp.Rational = sp.Rational(1, 10**10)) -> tuple[sp.Rational, sp.Rational]:
            num = int(round(float(pt.mid()) * 10**13))
            mid_r = sp.Rational(num, 10**13)
            return mid_r - half_w, mid_r + half_w

        # --- 1. S_1: lam=0 asymmetric (++++, ++-+) hitting interface b1 = t (4D in (S, t, r, b2)) ---
        def _eval_S1(x: list[arb]):
            S, t, r, b2 = x
            j1 = _feature_jet("++++", S, t, r, t, r_inv=False)
            j2 = _feature_jet("++-+", S, t, r, b2, r_inv=True)
            # b1 = t => d/dt of F_1(t*r, -t, t) is Ft + Fb! Wait: along b1=t, stationary eqs are Ft1+Fb1+Ft2?
            # No! Unconstrained stationary eqs evaluated AT b1=t: (Ft1 + Ft2 == 0, Fr1 + Fr2 == 0, Fb1 == 0, Fb2 == 0)!
            # So row 0 partial wrt t includes d(Ft1)/db1 * db1/dt = Ftb1!
            g = [j1["Ft"] + j2["Ft"], j1["Fr"] + j2["Fr"], j1["Fb"], j2["Fb"]]
            J = [
                [j1["FtS"] + j2["FtS"], j1["Ftt"] + j1["Ftb"] + j2["Ftt"], j1["Ftr"] + j2["Ftr"], j2["Ftb"]],
                [j1["FrS"] + j2["FrS"], j1["Ftr"] + j1["Frb"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j2["Frb"]],
                [j1["FbS"], j1["Ftb"] + j1["Fbb"], j1["Frb"], arb(0)],
                [j2["FbS"], j2["Ftb"], j2["Frb"], j2["Fbb"]],
            ]
            return g, J

        bx_S1 = _arb_krawczyk_fn(_eval_S1, [0.266397, 0.445385, 0.51898, 0.19330], box_rad=5e-8)
        S1_lo, S1_hi = _rat_bracket(bx_S1[0])
        S1_lo_a, S1_hi_a = rat_to_arb(S1_lo, dps), rat_to_arb(S1_hi, dps)
        assert S1_lo_a < bx_S1[0] < S1_hi_a
        seed_S1_4 = [float(bx_S1[1].mid()), float(bx_S1[2].mid()), float(bx_S1[1].mid()), float(bx_S1[3].mid())]
        chk_S1_lo, _ = _asym_stat_value_fixed("++++", "++-+", S1_lo_a, arb(0), seed_S1_4, w=5e-8)
        chk_S1_hi, _ = _asym_stat_value_fixed("++-+", "++-+", S1_hi_a, arb(0), seed_S1_4, w=5e-8)
        assert (chk_S1_lo[2] - chk_S1_lo[0]) > arb(0) and (chk_S1_hi[2] - chk_S1_hi[0]) < arb(0)

        # --- 2. S_2: lam=0 coexistence asym S-II == sym S-II* (7D: S, t_as, r_as, b1, b2, t_sy, b_sy) ---
        def _eval_S2(x: list[arb]):
            S, ta, ra, b1, b2, ts, bs = x
            j1 = _feature_jet("++-+", S, ta, ra, b1, r_inv=False)
            j2 = _feature_jet("++-+", S, ta, ra, b2, r_inv=True)
            js = _feature_jet("++-+", S, ts, arb(1), bs, r_inv=False)
            gt_a = j1["Ft"] + j2["Ft"]
            gr_a = j1["Fr"] + j2["Fr"]
            gb1_a, gb2_a = j1["Fb"], j2["Fb"]
            gt_s, gb_s = 2 * js["Ft"], 2 * js["Fb"]
            g = [gt_a, gr_a, gb1_a, gb2_a, gt_s, gb_s, j1["F"] + j2["F"] - 2 * js["F"]]
            J = [
                [j1["FtS"] + j2["FtS"], j1["Ftt"] + j2["Ftt"], j1["Ftr"] + j2["Ftr"], j1["Ftb"], j2["Ftb"], arb(0), arb(0)],
                [j1["FrS"] + j2["FrS"], j1["Ftr"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j1["Frb"], j2["Frb"], arb(0), arb(0)],
                [j1["FbS"], j1["Ftb"], j1["Frb"], j1["Fbb"], arb(0), arb(0), arb(0)],
                [j2["FbS"], j2["Ftb"], j2["Frb"], arb(0), j2["Fbb"], arb(0), arb(0)],
                [2 * js["FtS"], arb(0), arb(0), arb(0), arb(0), 2 * js["Ftt"], 2 * js["Ftb"]],
                [2 * js["FbS"], arb(0), arb(0), arb(0), arb(0), 2 * js["Ftb"], 2 * js["Fbb"]],
                [j1["FS"] + j2["FS"] - 2 * js["FS"], gt_a, gr_a, gb1_a, gb2_a, -gt_s, -gb_s],
            ]
            return g, J

        bx_S2 = _arb_krawczyk_fn(_eval_S2, [0.293596307, 0.4726395, 0.5635732, 0.4252299, 0.1978052, 0.5700829, 0.3337359], box_rad=5e-8)
        S2_lo, S2_hi = _rat_bracket(bx_S2[0])
        S2_lo_a, S2_hi_a = rat_to_arb(S2_lo, dps), rat_to_arb(S2_hi, dps)
        assert S2_lo_a < bx_S2[0] < S2_hi_a
        as_seed2 = [float(bx_S2[i].mid()) for i in (1, 2, 3, 4)]
        sy_seed2 = [float(bx_S2[i].mid()) for i in (5, 6)]
        _, Las_lo = _asym_stat_value_fixed("++-+", "++-+", S2_lo_a, arb(0), as_seed2, w=5e-8)
        _, Lsy_lo = _sym_stat_value_fixed(S2_lo_a, arb(0), sy_seed2, w=5e-8)
        _, Las_hi = _asym_stat_value_fixed("++-+", "++-+", S2_hi_a, arb(0), as_seed2, w=5e-8)
        _, Lsy_hi = _sym_stat_value_fixed(S2_hi_a, arb(0), sy_seed2, w=5e-8)
        assert Las_lo < Lsy_lo and Lsy_hi < Las_hi

        # --- 3. S_*: Triple point where S-II* <-> asym coexistence hits b1 = t (7D: S, lam, t_as, r_as, b2, t_sy, b_sy) ---
        def _eval_Sstar(x: list[arb]):
            S, lam, ta, ra, b2, ts, bs = x
            j1 = _feature_jet("++++", S, ta, ra, ta, r_inv=False)
            j2 = _feature_jet("++-+", S, ta, ra, b2, r_inv=True)
            js = _feature_jet("++-+", S, ts, arb(1), bs, r_inv=False)
            gt_a = j1["Ft"] + j2["Ft"] + 4 * lam * ta
            gr_a = j1["Fr"] + j2["Fr"]
            gb1_a, gb2_a = j1["Fb"], j2["Fb"]
            gt_s = 2 * js["Ft"] + 4 * lam * ts
            gb_s = 2 * js["Fb"]
            g = [
                gt_a,
                gr_a,
                gb1_a,
                gb2_a,
                gt_s,
                gb_s,
                (j1["F"] + j2["F"] + 2 * lam * _arb_sq(ta)) - (2 * js["F"] + 2 * lam * _arb_sq(ts)),
            ]
            J = [
                [j1["FtS"] + j2["FtS"], 4 * ta, j1["Ftt"] + j1["Ftb"] + j2["Ftt"] + 4 * lam, j1["Ftr"] + j2["Ftr"], j2["Ftb"], arb(0), arb(0)],
                [j1["FrS"] + j2["FrS"], arb(0), j1["Ftr"] + j1["Frb"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j2["Frb"], arb(0), arb(0)],
                [j1["FbS"], arb(0), j1["Ftb"] + j1["Fbb"], j1["Frb"], arb(0), arb(0), arb(0)],
                [j2["FbS"], arb(0), j2["Ftb"], j2["Frb"], j2["Fbb"], arb(0), arb(0)],
                [2 * js["FtS"], 4 * ts, arb(0), arb(0), arb(0), 2 * js["Ftt"] + 4 * lam, 2 * js["Ftb"]],
                [2 * js["FbS"], arb(0), arb(0), arb(0), arb(0), 2 * js["Ftb"], 2 * js["Fbb"]],
                [
                    j1["FS"] + j2["FS"] - 2 * js["FS"],
                    2 * (_arb_sq(ta) - _arb_sq(ts)),
                    gt_a + gb1_a,
                    gr_a,
                    gb2_a,
                    -gt_s,
                    -gb_s,
                ],
            ]
            return g, J

        bx_Sstar = _arb_krawczyk_fn(_eval_Sstar, [0.344118393, 0.005155142, 0.4022192, 0.4368765, 0.1286528, 0.5893292, 0.2978970], box_rad=5e-8)
        Sstar_lo, Sstar_hi = _rat_bracket(bx_Sstar[0], sp.Rational(1, 10**9))
        Sstar_lo_a, Sstar_hi_a = rat_to_arb(Sstar_lo, dps), rat_to_arb(Sstar_hi, dps)
        assert Sstar_lo_a < bx_Sstar[0] < Sstar_hi_a
        # Sign check: along S-II* <-> asym coexistence, b1 - t < 0 at Sstar_lo (S-II) and > 0 at Sstar_hi (S-I)
        def _tr_band_chk(c1_ch: str, S_val: arb):
            def _ev(x: list[arb]):
                lam, ta, ra, b1, b2, ts, bs = x
                j1 = _feature_jet(c1_ch, S_val, ta, ra, b1, r_inv=False)
                j2 = _feature_jet("++-+", S_val, ta, ra, b2, r_inv=True)
                js = _feature_jet("++-+", S_val, ts, arb(1), bs, r_inv=False)
                gt_a = j1["Ft"] + j2["Ft"] + 4 * lam * ta
                gr_a = j1["Fr"] + j2["Fr"]
                gb1_a, gb2_a = j1["Fb"], j2["Fb"]
                gt_s, gb_s = 2 * js["Ft"] + 4 * lam * ts, 2 * js["Fb"]
                g = [gt_a, gr_a, gb1_a, gb2_a, gt_s, gb_s, (j1["F"] + j2["F"] + 2 * lam * _arb_sq(ta)) - (2 * js["F"] + 2 * lam * _arb_sq(ts))]
                J = [
                    [4 * ta, j1["Ftt"] + j2["Ftt"] + 4 * lam, j1["Ftr"] + j2["Ftr"], j1["Ftb"], j2["Ftb"], arb(0), arb(0)],
                    [arb(0), j1["Ftr"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j1["Frb"], j2["Frb"], arb(0), arb(0)],
                    [arb(0), j1["Ftb"], j1["Frb"], j1["Fbb"], arb(0), arb(0), arb(0)],
                    [arb(0), j2["Ftb"], j2["Frb"], arb(0), j2["Fbb"], arb(0), arb(0)],
                    [4 * ts, arb(0), arb(0), arb(0), arb(0), 2 * js["Ftt"] + 4 * lam, 2 * js["Ftb"]],
                    [arb(0), arb(0), arb(0), arb(0), arb(0), 2 * js["Ftb"], 2 * js["Fbb"]],
                    [2 * (_arb_sq(ta) - _arb_sq(ts)), gt_a, gr_a, gb1_a, gb2_a, -gt_s, -gb_s],
                ]
                return g, J
            sd = [float(bx_Sstar[i].mid()) for i in (1, 2, 3, 2, 4, 5, 6)]
            return _arb_krawczyk_fn(_ev, sd, box_rad=5e-8)

        chk_star_lo = _tr_band_chk("++-+", Sstar_lo_a)
        chk_star_hi = _tr_band_chk("++++", Sstar_hi_a)
        assert (chk_star_lo[3] - chk_star_lo[1]) < arb(0) and (chk_star_hi[3] - chk_star_hi[1]) > arb(0)

        # --- 4. S_A: lam_sym(S) == lam_loc*(S, 1) (3D: S, t_s, b_s using exact _lam_loc_I1_arb & its d/dS!) ---
        def _lam_loc_and_deriv(S_iv: arb) -> tuple[arb, arb]:
            S2 = _arb_sq(S_iv)
            S3 = S2 * S_iv
            S4 = _arb_sq(S2)
            rad = 12 * S4 + 4 * S3 - 3 * S2 + 2 * S_iv + 1
            drad = 48 * S3 + 12 * S2 - 6 * S_iv + 2
            sq = rad.sqrt()
            dsq = drad / (2 * sq)
            den = 4 * S2 - S_iv + 1 + sq
            dden = 8 * S_iv - 1 + dsq
            th = _arb_sq(1 - S_iv) / den
            dth = (-2 * (1 - S_iv) * den - _arb_sq(1 - S_iv) * dden) / _arb_sq(den)
            th2, th3 = _arb_sq(th), _arb_sq(th) * th
            c2_n = (
                9 * S3 - 16 * S2 * th3 + 48 * S2 * th2 - 12 * S2 * th + S2
                + 16 * S_iv * th3 - 12 * S_iv * th2 + 24 * S_iv * th - 13 * S_iv + 12 * th2 - 12 * th + 3
            )
            dc2_dS = 27 * S2 - 32 * S_iv * th3 + 96 * S_iv * th2 - 24 * S_iv * th + 2 * S_iv + 16 * th3 - 12 * th2 + 24 * th - 13
            dc2_dth = (
                -48 * S2 * th2 + 96 * S2 * th - 12 * S2
                + 48 * S_iv * th2 - 24 * S_iv * th + 24 * S_iv + 24 * th - 12
            )
            return -c2_n / 96, -(dc2_dS + dc2_dth * dth) / 96

        def _eval_SA(x: list[arb]):
            S, ts, bs = x
            lam, dlam_dS = _lam_loc_and_deriv(S)
            v_iv, dv_iv = _v_and_dv(S)
            js = _feature_jet("++-+", S, ts, arb(1), bs, r_inv=False)
            gt = 2 * js["Ft"] + 4 * lam * ts
            gb = 2 * js["Fb"]
            gv = 2 * js["F"] + 2 * lam * _arb_sq(ts) - v_iv
            g = [gt, gb, gv]
            J = [
                [2 * js["FtS"] + 4 * ts * dlam_dS, 2 * js["Ftt"] + 4 * lam, 2 * js["Ftb"]],
                [2 * js["FbS"], 2 * js["Ftb"], 2 * js["Fbb"]],
                [2 * js["FS"] + 2 * _arb_sq(ts) * dlam_dS - dv_iv, gt, gb],
            ]
            return g, J

        bx_SA = _arb_krawczyk_fn(_eval_SA, [0.5016569324, 0.63929873, 0.18419679], box_rad=5e-8)
        SA_lo, SA_hi = _rat_bracket(bx_SA[0])
        SA_lo_a, SA_hi_a = rat_to_arb(SA_lo, dps), rat_to_arb(SA_hi, dps)
        assert SA_lo_a < bx_SA[0] < SA_hi_a
        seed_SA_sym = [float(_lam_loc_I1_arb(bx_SA[0]).mid()), float(bx_SA[1].mid()), float(bx_SA[2].mid())]
        chk_SA_lo = _sym_threshold_fixed_S(SA_lo_a, seed_SA_sym, w=5e-8)
        chk_SA_hi = _sym_threshold_fixed_S(SA_hi_a, seed_SA_sym, w=5e-8)
        assert (chk_SA_lo[0] - _lam_loc_I1_arb(SA_lo_a)) < arb(0) and (chk_SA_hi[0] - _lam_loc_I1_arb(SA_hi_a)) > arb(0)

        # --- 5. S_B: lam_III(S) == lam_sym(S) (8D: S, lam, t_III, r_III, b1, b2, t_sy, b_sy) ---
        def _eval_SB(x: list[arb]):
            S, lam, ta, ra, b1, b2, ts, bs = x
            v_iv, dv_iv = _v_and_dv(S)
            j1 = _feature_jet("++--", S, ta, ra, b1, r_inv=False)
            j2 = _feature_jet("++-+", S, ta, ra, b2, r_inv=True)
            js = _feature_jet("++-+", S, ts, arb(1), bs, r_inv=False)
            gt_a = j1["Ft"] + j2["Ft"] + 4 * lam * ta
            gr_a = j1["Fr"] + j2["Fr"]
            gb1_a, gb2_a = j1["Fb"], j2["Fb"]
            gv_a = j1["F"] + j2["F"] + 2 * lam * _arb_sq(ta) - v_iv
            gt_s = 2 * js["Ft"] + 4 * lam * ts
            gb_s = 2 * js["Fb"]
            gv_s = 2 * js["F"] + 2 * lam * _arb_sq(ts) - v_iv
            g = [gt_a, gr_a, gb1_a, gb2_a, gv_a, gt_s, gb_s, gv_s]
            J = [
                [j1["FtS"] + j2["FtS"], 4 * ta, j1["Ftt"] + j2["Ftt"] + 4 * lam, j1["Ftr"] + j2["Ftr"], j1["Ftb"], j2["Ftb"], arb(0), arb(0)],
                [j1["FrS"] + j2["FrS"], arb(0), j1["Ftr"] + j2["Ftr"], j1["Frr"] + j2["Frr"], j1["Frb"], j2["Frb"], arb(0), arb(0)],
                [j1["FbS"], arb(0), j1["Ftb"], j1["Frb"], j1["Fbb"], arb(0), arb(0), arb(0)],
                [j2["FbS"], arb(0), j2["Ftb"], j2["Frb"], arb(0), j2["Fbb"], arb(0), arb(0)],
                [j1["FS"] + j2["FS"] - dv_iv, 2 * _arb_sq(ta), gt_a, gr_a, gb1_a, gb2_a, arb(0), arb(0)],
                [2 * js["FtS"], 4 * ts, arb(0), arb(0), arb(0), arb(0), 2 * js["Ftt"] + 4 * lam, 2 * js["Ftb"]],
                [2 * js["FbS"], arb(0), arb(0), arb(0), arb(0), arb(0), 2 * js["Ftb"], 2 * js["Fbb"]],
                [2 * js["FS"] - dv_iv, 2 * _arb_sq(ts), arb(0), arb(0), arb(0), arb(0), gt_s, gb_s],
            ]
            return g, J

        bx_SB = _arb_krawczyk_fn(_eval_SB, [0.7633811191, 0.0391460896, 0.57159153, 0.84728885, 0.07764427, 0.05585298, 0.58064698, 0.06707924], box_rad=5e-8)
        SB_lo, SB_hi = _rat_bracket(bx_SB[0])
        SB_lo_a, SB_hi_a = rat_to_arb(SB_lo, dps), rat_to_arb(SB_hi, dps)
        assert SB_lo_a < bx_SB[0] < SB_hi_a
        sd_SB_III = [float(bx_SB[i].mid()) for i in (1, 2, 3, 4, 5)]
        sd_SB_sym = [float(bx_SB[i].mid()) for i in (1, 6, 7)]
        chk_SB_III_lo = _asym_threshold_fixed_S("++--", "++-+", SB_lo_a, sd_SB_III, w=5e-8)
        chk_SB_sym_lo = _sym_threshold_fixed_S(SB_lo_a, sd_SB_sym, w=5e-8)
        chk_SB_III_hi = _asym_threshold_fixed_S("++--", "++-+", SB_hi_a, sd_SB_III, w=5e-8)
        chk_SB_sym_hi = _sym_threshold_fixed_S(SB_hi_a, sd_SB_sym, w=5e-8)
        assert (chk_SB_III_lo[0] - chk_SB_sym_lo[0]) < arb(0) and (chk_SB_III_hi[0] - chk_SB_sym_hi[0]) > arb(0)

        # --- 6. S_pitch: psi''(0) == 0 on S-II* at lam_sym (4D: S, lam, t, b) ---
        S_v, t_v, b1_v = sp.symbols("S t b1", real=True)
        Fa_s = CHAMBER_GRAD["++-+"] [0](S_v, t_v, -t_v, b1_v)
        Faa_s, _, Fab_s, _, _, Fbb_s = CHAMBER_HESS["++-+"] (S_v, t_v, -t_v, b1_v)
        psi2_expr = sp.cancel(t_v * Fa_s + t_v**2 * (Faa_s - Fab_s**2 / Fbb_s))
        psi2_c = _compile_nd(psi2_expr, (S_v, t_v, b1_v))
        psi2_dS = _compile_nd(sp.diff(psi2_expr, S_v), (S_v, t_v, b1_v))
        psi2_dt = _compile_nd(sp.diff(psi2_expr, t_v), (S_v, t_v, b1_v))
        psi2_db = _compile_nd(sp.diff(psi2_expr, b1_v), (S_v, t_v, b1_v))

        def _eval_Spitch(x: list[arb]):
            S, lam, ts, bs = x
            v_iv, dv_iv = _v_and_dv(S)
            js = _feature_jet("++-+", S, ts, arb(1), bs, r_inv=False)
            gt = 2 * js["Ft"] + 4 * lam * ts
            gb = 2 * js["Fb"]
            gv = 2 * js["F"] + 2 * lam * _arb_sq(ts) - v_iv
            p2 = _eval_nd(psi2_c, (S, ts, bs))
            g = [gt, gb, gv, p2]
            J = [
                [2 * js["FtS"], 4 * ts, 2 * js["Ftt"] + 4 * lam, 2 * js["Ftb"]],
                [2 * js["FbS"], arb(0), 2 * js["Ftb"], 2 * js["Fbb"]],
                [2 * js["FS"] - dv_iv, 2 * _arb_sq(ts), gt, gb],
                [_eval_nd(psi2_dS, (S, ts, bs)), arb(0), _eval_nd(psi2_dt, (S, ts, bs)), _eval_nd(psi2_db, (S, ts, bs))],
            ]
            return g, J

        bx_Sp = _arb_krawczyk_fn(_eval_Spitch, [0.7645753847, 0.0391132485, 0.58022994, 0.06668442], box_rad=5e-8)
        Sp_lo, Sp_hi = _rat_bracket(bx_Sp[0])
        Sp_lo_a, Sp_hi_a = rat_to_arb(Sp_lo, dps), rat_to_arb(Sp_hi, dps)
        assert Sp_lo_a < bx_Sp[0] < Sp_hi_a
        sd_Sp = [float(bx_Sp[i].mid()) for i in (1, 2, 3)]
        chk_Sp_lo = _sym_threshold_fixed_S(Sp_lo_a, sd_Sp, w=5e-8)
        chk_Sp_hi = _sym_threshold_fixed_S(Sp_hi_a, sd_Sp, w=5e-8)
        assert _eval_nd(psi2_c, (Sp_lo_a, chk_Sp_lo[1], chk_Sp_lo[2])) > arb(0)
        assert _eval_nd(psi2_c, (Sp_hi_a, chk_Sp_hi[1], chk_Sp_hi[2])) < arb(0)

        s_tri_arb = law["S_tri_arb_val"]
        assert (
            arb(0)
            < s_tri_arb
            < bx_S1[0]
            < bx_S2[0]
            < bx_Sstar[0]
            < bx_SA[0]
            < bx_SB[0]
            < bx_Sp[0]
            < arb(1)
        )
        lam_star_arb = bx_Sstar[1]

        return {
            "certified": True,
            "small_t_law": {
                "S_tri_poly": law["S_tri_poly"],
                "S_tri_arb": law["S_tri_arb"],
                "c4_red_at_S_tri_arb": law["c4_red_at_S_tri_arb"],
                "lam_loc_at_S_tri_arb": law["lam_loc_at_S_tri_arb"],
                "c3_negative_below_S_tri": True,
                "c3_positive_above_S_tri": True,
            },
            "landmarks": {
                "S_tri": {"arb": str(s_tri_arb)},
                "S_1": {"bracket": [str(S1_lo), str(S1_hi)], "arb": str(bx_S1[0]), "t_0": str(bx_S1[1]), "r_0": str(bx_S1[2])},
                "S_2": {"bracket": [str(S2_lo), str(S2_hi)], "arb": str(bx_S2[0]), "t_asym": str(bx_S2[1]), "t_sym": str(bx_S2[5])},
                "S_star": {"bracket": [str(Sstar_lo), str(Sstar_hi)], "arb": str(bx_Sstar[0]), "lam_star": str(lam_star_arb)},
                "S_A": {"bracket": [str(SA_lo), str(SA_hi)], "arb": str(bx_SA[0]), "lam_A": str(_lam_loc_I1_arb(bx_SA[0]))},
                "S_B": {"bracket": [str(SB_lo), str(SB_hi)], "arb": str(bx_SB[0]), "lam_B": str(bx_SB[1]), "r_III": str(bx_SB[3])},
                "S_pitch": {"bracket": [str(Sp_lo), str(Sp_hi)], "arb": str(bx_Sp[0]), "lam_pitch": str(bx_Sp[1])},
            },
            "elapsed_seconds": time.monotonic() - t0,
        }
    finally:
        flint.ctx.dps = prev_dps


def certify_I1_continuous_curves(dps: int = 80, lm_dict: dict[str, Any] | None = None) -> dict[str, Any]:
    """Certify panel continuations of lam_sym(S) on [0.294, 0.985], lam_III(S) on [S_B_hi, 0.980], and fold at S=1/10."""
    t0 = time.monotonic()
    prev_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        lm = (lm_dict if lm_dict is not None else certify_I1_landmarks(dps=dps))["landmarks"]
        S_v, t_v, b1_v = sp.symbols("S t b1", real=True)
        Fa_s = CHAMBER_GRAD["++-+"] [0](S_v, t_v, -t_v, b1_v)
        Faa_s, _, Fab_s, _, _, Fbb_s = CHAMBER_HESS["++-+"] (S_v, t_v, -t_v, b1_v)
        psi2_c = _compile_nd(sp.cancel(t_v * Fa_s + t_v**2 * (Faa_s - Fab_s**2 / Fbb_s)), (S_v, t_v, b1_v))

        SA_lo_f = float(sp.Rational(lm["S_A"]["bracket"][0]))
        SA_hi_f = float(sp.Rational(lm["S_A"]["bracket"][1]))
        Sp_lo_f = float(sp.Rational(lm["S_pitch"]["bracket"][0]))
        SB_hi_f = float(sp.Rational(lm["S_B"]["bracket"][1]))

        sym_panels = 0
        min_sym_gap_A = float("inf")
        min_sym_above_A = float("inf")
        min_psi2_below_pitch = float("inf")
        max_lam_sym_over_q = -float("inf")

        def _continue_panels(seg_start: float, seg_end: float, init_seed: list[float], n_init: int, step_fn) -> None:
            pts = [seg_start + (seg_end - seg_start) * j / n_init for j in range(n_init + 1)]
            # Process left-to-right carrying previous contracted midpoint so Newton never wanders
            stk = list(reversed([(pts[j], pts[j + 1]) for j in range(n_init)]))
            seed = list(init_seed)
            while stk:
                sl, sh = stk.pop()
                Siv = _iv_from_floats(sl, sh)
                try:
                    cbox = step_fn(sl, sh, Siv, seed)
                    seed = [float(v.mid()) for v in cbox]
                except (AssertionError, ZeroDivisionError):
                    assert (sh - sl) > 1e-6 and (sym_panels + iii_panels) < 4000, f"Panel stalled on [{sl}, {sh}]"
                    sm = 0.5 * (sl + sh)
                    # Push right half first so left half pops next cleanly
                    stk.append((sm, sh))
                    stk.append((sl, sm))

        # 1. Sym threshold continuation on [0.294, SA_lo], [SA_hi, Sp_lo], [Sp_lo, 0.985]
        seed_sym_start = [0.00004, float(sp.Rational(lm["S_2"]["t_sym"].split()[0].lstrip("["))), 0.3337]
        # Clean numeric start from landmark brackets directly:
        seed_sym_0 = [3.8e-5, 0.5701, 0.3337]
        seed_sym_A = [float(arb(lm["S_A"]["lam_A"]).mid()), 0.6393, 0.1842]
        seed_sym_P = [float(arb(lm["S_pitch"]["lam_pitch"]).mid()), 0.5802, 0.0667]

        def _sym_step(sl: float, sh: float, Siv: arb, sd: list[float]) -> list[arb]:
            nonlocal sym_panels, min_sym_gap_A, min_sym_above_A, min_psi2_below_pitch, max_lam_sym_over_q
            w = max(5e-6, 1.5 * (sh - sl))
            cbox = _sym_threshold_fixed_S(Siv, sd, w=w)
            assert cbox[2] > arb(0) and (cbox[2] - cbox[1]) < arb(0)
            lam_s_iv = cbox[0]
            lam_l_iv = _lam_loc_I1_arb(Siv)
            assert (lam_s_iv / (1 - Siv)) < arb(1) / 3
            max_lam_sym_over_q = max(max_lam_sym_over_q, float((lam_s_iv / (1 - Siv)).upper()))
            if sh <= SA_lo_f:
                assert lam_l_iv > lam_s_iv
                min_sym_gap_A = min(min_sym_gap_A, float((lam_l_iv - lam_s_iv).lower()))
            elif sl >= SA_hi_f:
                assert lam_s_iv > lam_l_iv
                min_sym_above_A = min(min_sym_above_A, float((lam_s_iv - lam_l_iv).lower()))
            if sl >= SA_hi_f and sh <= Sp_lo_f:
                p2 = _eval_nd(psi2_c, [Siv, cbox[1], cbox[2]])
                assert p2 > arb(0)
                min_psi2_below_pitch = min(min_psi2_below_pitch, float(p2.lower()))
            sym_panels += 1
            return cbox

        _continue_panels(0.294, SA_lo_f, seed_sym_0, 60, _sym_step)
        _continue_panels(SA_hi_f, Sp_lo_f, seed_sym_A, 60, _sym_step)
        _continue_panels(Sp_lo_f, 0.985, seed_sym_P, 80, _sym_step)

        # 2. Asymmetric S-III continuation on [SB_hi, 0.980], coupled with S-II*
        iii_panels = 0
        min_III_minus_sym = float("inf")
        seed_III_0 = [
            float(arb(lm["S_B"]["lam_B"]).mid()), 0.57159, 0.84729, 0.07764, 0.05585,
            float(arb(lm["S_B"]["lam_B"]).mid()), 0.58065, 0.06708,
        ]

        def _iii_step(sl: float, sh: float, Siv: arb, sd: list[float]) -> list[arb]:
            nonlocal iii_panels, min_III_minus_sym
            w = max(8e-6, 3.0 * (sh - sl))
            c_iii = _asym_threshold_fixed_S("++--", "++-+", Siv, sd[:5], w=w)
            c_sym = _sym_threshold_fixed_S(Siv, sd[5:], w=max(5e-6, 1.5 * (sh - sl)))
            t_b, r_b, b1_b, b2_b = c_iii[1], c_iii[2], c_iii[3], c_iii[4]
            a_b, c_b = t_b * r_b, t_b / r_b
            assert b1_b > arb(0) and (b1_b - t_b) < arb(0) and (a_b - t_b + b1_b) < arb(0)
            assert b2_b > arb(0) and (b2_b - t_b) < arb(0) and (c_b - t_b + b2_b) > arb(0)
            gap_3 = c_iii[0] - c_sym[0]
            assert gap_3 > arb(0) and (c_iii[0] / (1 - Siv)) < arb(1) / 3
            min_III_minus_sym = min(min_III_minus_sym, float(gap_3.lower()))
            iii_panels += 1
            return [float(v.mid()) for v in c_iii] + [float(v.mid()) for v in c_sym]

        # Adapt _continue_panels slightly since _iii_step returns list[float] vs list[arb]:
        pts_iii = [SB_hi_f + (0.980 - SB_hi_f) * j / 120 for j in range(121)]
        stk_iii = list(reversed([(pts_iii[j], pts_iii[j + 1]) for j in range(120)]))
        seed_3 = list(seed_III_0)
        while stk_iii:
            sl, sh = stk_iii.pop()
            Siv = _iv_from_floats(sl, sh)
            try:
                seed_3 = _iii_step(sl, sh, Siv, seed_3)
            except (AssertionError, ZeroDivisionError):
                assert (sh - sl) > 1e-6 and iii_panels < 4000, f"S-III panel stalled on [{sl}, {sh}]"
                sm = 0.5 * (sl + sh)
                stk_iii.append((sm, sh))
                stk_iii.append((sl, sm))

        # Subcritical fold certificate at S = 1/10 (< S_tri)
        S10_a = rat_to_arb(sp.Rational(1, 10), dps)
        c_fold = _asym_threshold_fixed_S("++++", "++-+", S10_a, [0.00286275, 0.0409, 0.0409, 0.468, 0.0177], w=5e-8)
        lam_fold_10 = c_fold[0]
        lam_loc_10 = _lam_loc_I1_arb(S10_a)
        assert lam_fold_10 > lam_loc_10
        assert (c_fold[3] - c_fold[1]) > arb(0)
        assert c_fold[4] > arb(0) and (c_fold[4] - c_fold[1]) < arb(0)

        return {
            "certified": True,
            "sym_panels_certified": sym_panels,
            "min_lam_loc_minus_sym_on_S2_SA": min_sym_gap_A,
            "min_lam_sym_minus_loc_above_SA": min_sym_above_A,
            "min_psi2_on_SA_Spitch": min_psi2_below_pitch,
            "max_lam_sym_over_q": max_lam_sym_over_q,
            "iii_panels_certified": iii_panels,
            "min_lam_III_minus_sym_above_SB": min_III_minus_sym,
            "subcritical_fold_S_1_10": {
                "lam_fold_arb": str(lam_fold_10),
                "lam_loc_arb": str(lam_loc_10),
                "excess_above_lam_loc": str(lam_fold_10 - lam_loc_10),
                "t_fold_arb": str(c_fold[1]),
                "r_fold_arb": str(c_fold[2]),
            },
            "elapsed_seconds": time.monotonic() - t0,
        }
    finally:
        flint.ctx.dps = prev_dps


def certify_I1_anchor_suite(cert_dir: Path | None = None, dps: int = 60) -> dict[str, Any]:
    """Run & replay unrestricted solve_certified anchors spanning all seven S-regimes at I=1."""
    from check_global_certificate import verify_global_certificate

    if cert_dir is None:
        cert_dir = ROOT / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.monotonic()

    def _lam_loc_exact(S_r: sp.Basic) -> sp.Expr:
        env = ExactAlgebraicEnv.from_inputs(S_r, 1, sp.Rational(1, 100))
        return sp.simplify(_local_bifurcation_quantities(env)["lam_loc"])

    law = exact_I1_small_t_law(dps=80)
    S_tri = law["S_tri_root"]

    anchors: list[tuple[str, sp.Basic, int, sp.Basic, str]] = [
        ("mc-s1_10-001", sp.Rational(1, 10), 1, sp.Rational(1, 1000), "NON_AXIS_OPTIMAL"),
        ("mc-s1_10-0029", sp.Rational(1, 10), 1, sp.Rational(29, 10000), "AXIS_ONLY_OPTIMAL"),
        ("mc-stri-001", S_tri, 1, sp.Rational(1, 1000), "NON_AXIS_OPTIMAL"),
        ("mc-stri-loc", S_tri, 1, _lam_loc_exact(S_tri), "AXIS_ONLY_OPTIMAL"),
        ("mc-s1_5-002", sp.Rational(1, 5), 1, sp.Rational(1, 500), "NON_AXIS_OPTIMAL"),
        ("mc-s1_5-loc", sp.Rational(1, 5), 1, _lam_loc_exact(sp.Rational(1, 5)), "AXIS_ONLY_OPTIMAL"),
        ("mc-s7_25-0005", sp.Rational(7, 25), 1, sp.Rational(1, 2000), "NON_AXIS_OPTIMAL"),
        ("mc-s7_25-005", sp.Rational(7, 25), 1, sp.Rational(1, 200), "NON_AXIS_OPTIMAL"),
        ("mc-s7_25-loc", sp.Rational(7, 25), 1, _lam_loc_exact(sp.Rational(7, 25)), "AXIS_ONLY_OPTIMAL"),
        ("mc-s1_3-003", sp.Rational(1, 3), 1, sp.Rational(3, 1000), "NON_AXIS_OPTIMAL"),
        ("mc-s1_3-0042", sp.Rational(1, 3), 1, sp.Rational(21, 5000), "NON_AXIS_OPTIMAL"),
        ("mc-s1_3-005", sp.Rational(1, 3), 1, sp.Rational(1, 200), "NON_AXIS_OPTIMAL"),
        ("mc-s1_3-loc", sp.Rational(1, 3), 1, _lam_loc_exact(sp.Rational(1, 3)), "AXIS_ONLY_OPTIMAL"),
        ("mc-s3_5-loc", sp.Rational(3, 5), 1, _lam_loc_exact(sp.Rational(3, 5)), "NON_AXIS_OPTIMAL"),
        ("mc-s4_5-035", sp.Rational(4, 5), 1, sp.Rational(7, 200), "NON_AXIS_OPTIMAL"),
        ("mc-s4_5-0373", sp.Rational(4, 5), 1, sp.Rational(373, 10000), "NON_AXIS_OPTIMAL"),
        ("mc-s4_5-0376", sp.Rational(4, 5), 1, sp.Rational(376, 10000), "AXIS_ONLY_OPTIMAL"),
        ("mc-s9_10-020", sp.Rational(9, 10), 1, sp.Rational(1, 50), "NON_AXIS_OPTIMAL"),
        ("mc-s9_10-025", sp.Rational(9, 10), 1, sp.Rational(1, 40), "NON_AXIS_OPTIMAL"),
        ("mc-s9_10-0257", sp.Rational(9, 10), 1, sp.Rational(257, 10000), "AXIS_ONLY_OPTIMAL"),
    ]

    results = []
    for name, S_r, I_r, lam_r, expected_status in anchors:
        rep = solve_certified(S_r, I_r, lam_r, dps=dps)
        assert rep.get("certified") is True, f"{name} failed to certify: {rep}"
        assert rep["status"] == expected_status, f"{name}: got {rep['status']} != {expected_status}"
        chk = verify_global_certificate(rep)
        assert chk.get("verified") is True, f"{name} replay failed: {chk}"
        p = cert_dir / f"{name}.json"
        p.write_text(json.dumps(rep, indent=2), encoding="utf-8")
        gm = rep.get("global_minimizers", [])
        summary = {
            "name": name,
            "S": str(S_r),
            "lam": str(lam_r),
            "status": rep["status"],
            "n_minimizers": len(gm),
            "symmetric": [m.get("symmetric") for m in gm[:2]],
            "t_sample": str(gm[0].get("t_interval")) if gm else "0",
            "elapsed": rep["elapsed_seconds"],
            "file": str(p),
        }
        results.append(summary)
        print(f"  [PASS] {name}: {rep['status']} mins={len(gm)} sym={summary['symmetric']} ({rep['elapsed_seconds']:.1f}s)", flush=True)

    return {
        "certified": True,
        "anchors": results,
        "total_elapsed_seconds": time.monotonic() - t_all,
    }

