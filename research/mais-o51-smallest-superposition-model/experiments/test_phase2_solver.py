"""Comprehensive deterministic Phase 2 verification suite (Tasks 2.1, 2.2, 2.3, 2.4).

Runs:
1. Task 2.1 independent truncated-power identity & limit verification.
2. Task 2.2 & 2.4 end-to-end certified solves across rational, algebraic, I > 1,
   exact local-bifurcation, exact coexistence, asymmetric S-I, and multi-phase
   transition instances, saving reproducible certificate JSONs under certificates/
   and verifying every certificate via independent replay (check_global_certificate.py).
3. Task 2.3 explicit degeneracy checks: repeated roots, vanishing leading coefficients,
   dead-boundary factors, continuous bias family (----), positive-dimensional curves,
   chamber-interface deduplication, equal objectives, tricritical c3 == 0 / c4_red > 0,
   local axis limits, and fail-closed UNRESOLVED handling.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import time
import flint
from flint import arb
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "solver"))
sys.path.insert(0, str(ROOT / "experiments"))

import algebraic_core as ac
import certified_global as cg
import chamber_kernels as ck
import check_global_certificate as cgc
import exact_elim as ee
import unified_loss as ul


def test_task21_truncated_power() -> None:
    print("=== [1/4] Task 2.1: Truncated-Power Identity & Axis Limits ===", flush=True)
    S, a, z, b = sp.symbols("S a z b", real=True, positive=True)
    S_g, a_g, z_g, b_g = sp.symbols("S_g a_g z_g b_g", real=True)
    for code in ck.POSITIVE_CODES + ck.NEGATIVE_CODES:
        if code == "----":
            assert sp.simplify(ul.chamber_loss(S_g, a_g, z_g, b_g, code) - (1 - S_g) / 3) == 0
            continue
        diff_f = sp.simplify(ul.chamber_loss(S_g, a_g, z_g, b_g, code) - ck.CHAMBER_F[code](S_g, a_g, z_g, b_g))
        assert diff_f == 0, f"chamber_loss mismatch in {code}: {diff_f}"
    # Check truncated_power_M, z -> 0+, a -> 0+, and (a,z) -> (0,0) limits
    Sv = sp.Rational(2, 5)
    aa_d = sp.Symbol("aa_d", real=True, positive=True)
    M_num = ul.truncated_power_M(Sv, aa_d, sp.Rational(-1, 3), sp.Rational(1, 5))
    F_from_M = sp.cancel((1 - Sv) / 3 + M_num.subs(aa_d, sp.Rational(1, 2)) - sp.diff(M_num, aa_d).subs(aa_d, sp.Rational(1, 2)))
    assert sp.simplify(F_from_M - ul.chamber_loss(Sv, sp.Rational(1, 2), sp.Rational(-1, 3), sp.Rational(1, 5), "++-+")) == 0
    for bv in (sp.Rational(-1, 3), sp.Rational(1, 5), sp.Rational(4, 3)):
        code_z0 = "-+-+" if bv < 0 else "++++"
        lim_zp = sp.limit(ul.chamber_loss(Sv, sp.Rational(1, 2), z_g, bv, code_z0), z_g, 0, "+")
        assert sp.simplify(lim_zp - ul.scalar_loss_z0(Sv, sp.Rational(1, 2), bv)) == 0
    lim_ap = sp.limit(ul.chamber_loss(Sv, a, sp.Rational(1, 2), sp.Rational(1, 5), "++++"), a, 0, "+")
    assert sp.simplify(lim_ap - ul.scalar_loss_a0(Sv, sp.Rational(1, 2), sp.Rational(1, 5))) == 0
    assert sp.simplify(ul.scalar_loss_00(Sv, sp.Rational(1, 2) * (1 - Sv)) - ((1 - Sv) / 3 - ((1 - Sv) / 2) ** 2)) == 0
    print("PASS Task 2.1", flush=True)


def test_task23_degeneracies() -> None:
    print("=== [2/4] Task 2.3 & 2.4: Degeneracies, Equalities, & Fail-Closed UNRESOLVED ===", flush=True)
    # 1. Exact algebraic comparisons & fail-closed UNRESOLVED
    env_q = ac.ExactAlgebraicEnv.from_inputs(sp.Rational(1, 2), 1, sp.Rational(1, 100))
    s_eq, m_eq = ac.compare_algebraic_values(
        env_q,
        ac.AlgebraicValueSpec(kind="expr", expr=sp.sqrt(2)),
        ac.AlgebraicValueSpec(kind="expr", expr=sp.sqrt(8) / 2),
    )
    assert s_eq == 0 and m_eq == "EXACT_EXPR_SIGN"
    y_u = sp.Symbol("y_u")
    s_u_eq, m_u_eq = ac.compare_algebraic_values(
        env_q,
        ac.AlgebraicValueSpec(kind="univariate", poly=sp.Poly(y_u**2 - 2, y_u, domain=sp.QQ), var=y_u, box=(sp.Rational(1), sp.Rational(2)), val_expr=y_u),
        ac.AlgebraicValueSpec(kind="expr", expr=sp.sqrt(8) / 2),
    )
    assert s_u_eq == 0 and m_u_eq == "EXACT_ALGEBRAIC_EQUALITY_UNIQUE_ZERO"
    s_sep, _ = ac.compare_algebraic_values(
        env_q,
        ac.AlgebraicValueSpec(kind="expr", expr=sp.sqrt(2)),
        ac.AlgebraicValueSpec(kind="expr", expr=sp.sqrt(2) + sp.Rational(1, 10**80)),
    )
    assert s_sep == -1

    # Fail-closed UnresolvedAlgebraicComparison when arb_only overlaps with no minpoly
    unres_exc = False
    try:
        ac.compare_algebraic_values(
            env_q,
            ac.AlgebraicValueSpec(kind="arb_only", arb_fn=lambda dps: arb(1) + arb(0, 1e-10)),
            ac.AlgebraicValueSpec(kind="arb_only", arb_fn=lambda dps: arb(1) + arb(0, 1e-10)),
        )
    except ac.UnresolvedAlgebraicComparison:
        unres_exc = True
    assert unres_exc, "Expected UnresolvedAlgebraicComparison for ambiguous arb_only overlap"

    # check_global_certificate rejects UNRESOLVED
    rej_ok = False
    try:
        cgc.verify_global_certificate({"status": "UNRESOLVED", "certified": False, "params": {"S": "1/2", "I": "1", "lam": "1/100"}})
    except AssertionError:
        rej_ok = True
    assert rej_ok, "verify_global_certificate must reject UNRESOLVED certificates"

    # 2. Repeated root handler in ---+ chamber ((b+a+z)^2 double factor)
    prev_dps = flint.ctx.dps
    flint.ctx.dps = 60
    try:
        S_iv, _, _ = env_q.params_arb(60)
        q_iv = 1 - S_iv
        mu_iv = q_iv / 2
        v_iv = q_iv / 3 - q_iv * q_iv / 4
        lo_val, b_pt = cg._G_lower_point(S_iv, q_iv, mu_iv, v_iv, arb(1.5), arb(-0.5), -1)
        assert lo_val > arb(0) and b_pt.is_finite()
        # Repeated root inside _solve_cubic_monotone_arb: (b - 1)^2 * (b + 1) = b^3 - b^2 - b + 1
        roots_cub = cg._solve_cubic_monotone_arb([arb(1), arb(-1), arb(-1), arb(1)], arb(-2), arb(2))
        assert any(r.contains(1) for r in roots_cub) and any(r.contains(-1) for r in roots_cub)
    finally:
        flint.ctx.dps = prev_dps

    # 3. Extraneous denominator/dead-boundary factors (-1, -+--, -+--)
    elim_dead = ee.chamber_bivariate_elimination(sp.Rational(1, 2), 1, sp.Rational(1, 100), -1, "-+--", "-+--")
    assert len(elim_dead["dead_boundaries"]) == 2
    assert not any(br["Q1"].is_zero() or br["Q2"].is_zero() for br in elim_dead["branches"])

    # 4. Vanishing leading coefficient & singular continuous bias family (----)
    res_flat = ee.solve_chamber_box_algebraic(env_q, -1, "----", "----", arb(0.5), arb(1.0), arb(-5.0), arb(-5.0))
    assert res_flat["status"] == "RESOLVED_EMPTY" and res_flat["roots"] == []
    # Also check chamber elimination retains vanishing LC factors
    elim_lc = ee.chamber_bivariate_elimination(sp.Rational(1, 2), 1, sp.Rational(1, 100), -1, "++-+", "++++")
    assert elim_lc["status"] == "ELIMINATED" and len(elim_lc["factors_1"]) >= 1

    # 5. Positive-dimensional 1D stationary curve constancy + replay verification
    a_s, t_s, b1_s, b2_s = sp.symbols("a t b1 b2", real=True)
    L_syn = sp.Rational(1, 10) + (a_s - 2 * t_s) ** 2 + (b1_s - 1) ** 2 + (b2_s - 2) ** 2
    curve_args = (
        env_q, -1, "++++", "++++",
        a_s - 2 * t_s, sp.Poly(b1_s - 1, b1_s), sp.Poly(b2_s - 2, b2_s),
        sp.diff(L_syn, a_s), sp.diff(L_syn, t_s), L_syn,
        sp.Rational(1, 2), sp.Rational(3, 2), sp.Rational(1, 2), sp.Rational(4),
        arb(1), arb(2),
    )
    assert ee._analyze_pos_dim_curve(*curve_args)["status"] == "UNRESOLVED"
    comp = ee._sample_pos_dim_curve(*curve_args)
    assert comp["status"] == "UNVERIFIED_SAMPLES" and len(comp["components"]) == 1
    assert comp["components"][0]["L_iv"].contains(arb(1) / 10)
    # Verify check_global_certificate validates POSITIVE_DIMENSIONAL_COMPONENT
    posdim_orb = cg._expand_minimizer_orbits(comp["components"][0], 0)
    chk_pd = cgc.verify_global_certificate({
        "status": "NON_AXIS_OPTIMAL",
        "certified": True,
        "params": {"S": "1/2", "I": "1", "lam": "1/100"},
        "axis_value": "5/48",
        "global_minimizers": posdim_orb,
    })
    assert not chk_pd["verified"] and chk_pd["pos_dim_components_checked"] == 1

    # 6. Chamber-interface deduplication across adjacent chambers
    r_stub = {
        "kind": "KRAWCZYK_ROOT", "sign": -1, "chambers": ("++-+", "++++"),
        "t_iv": cg._iv_from_floats(0.499, 0.501), "a_iv": cg._iv_from_floats(0.999, 1.001),
        "c_iv": cg._iv_from_floats(0.249, 0.251), "b1_iv": cg._iv_from_floats(-1e-4, 1e-4),
        "b2_iv": cg._iv_from_floats(0.124, 0.126), "L_iv": cg._iv_from_floats(0.09, 0.091),
    }
    r_stub2 = {**r_stub, "chambers": ("-+-+", "++++")}
    dedup = cg._deduplicate_candidates([r_stub, r_stub2])
    assert len(dedup) == 1 and set(dedup[0]["chamber_interfaces"]) == {("++-+", "++++"), ("-+-+", "++++")}

    # 7. Exact MULTI_PHASE_NON_AXIS_COEXISTENCE comparison + replay verification
    env_mp = ac.ExactAlgebraicEnv.from_inputs(sp.Rational(1, 2), 1, sp.Rational(1, 100))
    spec1 = ac.AlgebraicValueSpec(kind="expr", expr=(sp.sqrt(2) - 1) / 5)  # ~0.08284 < 5/48
    spec2 = ac.AlgebraicValueSpec(kind="expr", expr=sp.sqrt(2) / 5 - sp.Rational(1, 5))
    cmp_mp, _ = ac.compare_algebraic_values(env_mp, spec1, spec2)
    assert cmp_mp == 0
    chk_mp_ok = cgc.verify_global_certificate({
        "status": "MULTI_PHASE_NON_AXIS_COEXISTENCE",
        "certified": True,
        "params": {"S": "1/2", "I": "1", "lam": "1/100"},
        "axis_value": "5/48",
        "global_minimizers": posdim_orb + [{**posdim_orb[0], "chambers": ("-+-+", "++++"), "curve_equation": "a - 3*t"}],
    })
    assert chk_mp_ok["verified"] and chk_mp_ok["pos_dim_components_checked"] == 2
    mp_mismatch_rej = False
    try:
        cgc.verify_global_certificate({
            "status": "MULTI_PHASE_NON_AXIS_COEXISTENCE",
            "certified": True,
            "params": {"S": "1/2", "I": "1", "lam": "1/100"},
            "axis_value": "5/48",
            "global_minimizers": posdim_orb + [{**posdim_orb[0], "L_interval": str(arb(1) / 11)}],
        })
    except AssertionError:
        mp_mismatch_rej = True
    assert mp_mismatch_rej, "Replay checker must reject non-overlapping MULTI_PHASE_NON_AXIS_COEXISTENCE values"

    # 8. Exact tricritical point (S_tri, I=1, lam_loc*(S_tri)) where c3_star == 0 and c4_red > 0
    d_tail = cg._small_t_tail_polynomials()
    S_s, I_s, lam_s, k_s, th_s, _ = d_tail["syms"]
    poly_e = 144 * S_s**6 - 360 * S_s**5 + 129 * S_s**4 - 12 * S_s**3 - 26 * S_s**2 - 4 * S_s + 1
    poly_p = sp.Poly(poly_e, S_s, domain=sp.QQ)
    S_tri = next(sp.CRootOf(poly_e, i) for i in range(6) if 0 < float(sp.CRootOf(poly_e, i).evalf()) < 1)

    def _to_anp(expr: sp.Expr) -> sp.Poly:
        if expr == S_s:
            return sp.Poly(S_s, S_s, domain=sp.QQ)
        if isinstance(expr, (int, sp.Integer, sp.Rational)):
            return sp.Poly(sp.Rational(expr), S_s, domain=sp.QQ)
        if isinstance(expr, sp.Add):
            acc = sp.Poly(0, S_s, domain=sp.QQ)
            for arg in expr.args:
                acc = (acc + _to_anp(arg)) % poly_p
            return acc
        if isinstance(expr, sp.Mul):
            acc = sp.Poly(1, S_s, domain=sp.QQ)
            for arg in expr.args:
                acc = (acc * _to_anp(arg)) % poly_p
            return acc
        if isinstance(expr, sp.Pow):
            base = _to_anp(expr.args[0])
            e_i = int(expr.args[1])
            if e_i < 0:
                base = sp.polys.polytools.invert(base, poly_p)
                e_i = -e_i
            res_p = sp.Poly(1, S_s, domain=sp.QQ)
            for _ in range(e_i):
                res_p = (res_p * base) % poly_p
            return res_p
        raise TypeError(f"Unsupported AST node: {expr}")

    q_s = 1 - S_s
    C_r = d_tail["++-+"]["C_red_expr"].subs({I_s: 1, lam_s: 0})
    cub = d_tail["++-+_extra"]["c3_expr"].subs({I_s: 1, k_s: sp.Rational(3, 4) * (q_s - 2 * th_s)})
    rem_t = sp.rem(sp.fraction(sp.together(cub))[0], sp.fraction(sp.together(sp.diff(C_r, th_s)))[0], th_s)
    th_e = -rem_t.subs(th_s, 0) / sp.diff(rem_t, th_s)
    k_e = sp.Rational(3, 4) * (q_s - 2 * th_e)
    R_e = 4 * S_s * q_s * th_e + q_s + 4 * S_s**2
    Ct_e = (18 * S_s**7 - 18 * S_s**6 + 82 * S_s**5 - 24 * S_s**4 - 3 * S_s**3 + 5 * S_s**2 + 3 * S_s + 1 - R_e**3) / (96 * S_s**2 * q_s**2)
    lam_e = ((q_s / 3 - (q_s / 2) ** 2) - Ct_e) / 2

    def _ev_kv(expr: sp.Expr) -> sp.Poly:
        return _to_anp(expr.subs({I_s: 1, k_s: k_e, th_s: th_e}))

    ex_d = d_tail["++-+_extra"]
    H00_p, H01_p, H11_p = (_ev_kv(ex_d["H0_exprs"][j]) for j in range(3))
    g0_p, g1_p = (_ev_kv(ex_d["grad_c3_exprs"][j]) for j in range(2))
    c4_p = _ev_kv(ex_d["c4_expr"])
    detH_p = (H00_p * H11_p - H01_p * H01_p) % poly_p
    num_p = (H11_p * g0_p * g0_p - 2 * H01_p * g0_p * g1_p + H00_p * g1_p * g1_p) % poly_p
    c4_red_p = (c4_p - num_p * sp.polys.polytools.invert(2 * detH_p, poly_p)) % poly_p

    lam_tri = _to_anp(lam_e).as_expr().subs(S_s, S_tri)
    th_tri = _to_anp(th_e).as_expr().subs(S_s, S_tri)
    k_tri = _to_anp(k_e).as_expr().subs(S_s, S_tri)
    c3_tri = _ev_kv(ex_d["c3_expr"]).as_expr().subs(S_s, S_tri)
    c4_red_tri = c4_red_p.as_expr().subs(S_s, S_tri)
    env_tri = ac.ExactAlgebraicEnv.from_inputs(S_tri, 1, lam_tri)
    local_tri = {
        "th_star": th_tri, "k_star": k_tri,
        "C_true": _to_anp(Ct_e).as_expr().subs(S_s, S_tri),
        "lam_loc": lam_tri, "c3_star": c3_tri, "c4_red": c4_red_tri,
    }
    assert env_tri.exact_sign(c3_tri) == 0 and env_tri.exact_sign(c4_red_tri) > 0
    tt_tri = cg._certify_small_t_tail(env_tri, local_tri, 0)
    assert tt_tri is not None and tt_tri > 0.0, f"Tricritical tail failed: {tt_tri}"
    print(f"  Tricritical c3==0 / c4_red>0 tail cutoff certified: t_tail={tt_tri}", flush=True)

    # 9. Local axis-approaching rational witness for lam < lam_loc*
    env_loc_below = ac.ExactAlgebraicEnv.from_inputs(sp.Rational(1, 2), 1, sp.Rational(1, 50))
    loc_half = cg._local_bifurcation_quantities(env_loc_below)
    loc_w = cg._generate_local_witness(env_loc_below, sp.Rational(5, 48), loc_half)
    assert loc_w is not None and env_loc_below.exact_sign(loc_w[0] - sp.Rational(5, 48)) < 0
    print("PASS Task 2.3 & 2.4 unit checks", flush=True)


def test_global_solver_and_certificates() -> None:
    print("=== [3/4] Task 2.2 & 2.4: Certified Global Solver Suite & Replay Artifacts ===", flush=True)
    x = sp.Symbol("x")
    lam_sym_35 = sp.CRootOf(
        439400000000000000 * x**7
        - 429936000000000000 * x**6
        + 178629187230000000000 * x**5
        + 478188022439081250000 * x**4
        + 100285166479515750000 * x**3
        - 61609523046673882500 * x**2
        + 19398289378088095650 * x
        - 583308824384356623,
        2,
    )
    S_r = sp.Rational(1, 2)
    R_half = sp.sqrt(12 * S_r**4 + 4 * S_r**3 - 3 * S_r**2 + 2 * S_r + 1)
    C_true_half = (
        18 * S_r**7 - 18 * S_r**6 + 82 * S_r**5 - 24 * S_r**4 - 3 * S_r**3 + 5 * S_r**2 + 3 * S_r + 1 - R_half**3
    ) / (96 * S_r**2 * (1 - S_r) ** 2)
    lam_loc_half = (sp.Rational(5, 48) - C_true_half) / 2

    cert_dir = ROOT / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)

    suite = [
        ("T11 axis >= Iv", sp.Rational(1, 2), 1, sp.Rational(1, 5), "AXIS_ONLY_OPTIMAL", 4, None),
        ("Axis below Iv (1/2, 1, 1/20)", sp.Rational(1, 2), 1, sp.Rational(1, 20), "AXIS_ONLY_OPTIMAL", 4, None),
        ("Exact lam_loc*(1/2, 1)", sp.Rational(1, 2), 1, lam_loc_half, "AXIS_ONLY_OPTIMAL", 4, None),
        ("Non-axis sym (1/2, 1, 1/100)", sp.Rational(1, 2), 1, sp.Rational(1, 100), "NON_AXIS_OPTIMAL", 2, "global-half-1-001.json"),
        ("Exact coex (3/5, 1, lam_sym)", sp.Rational(3, 5), 1, lam_sym_35, "AXIS_NON_AXIS_COEXISTENCE", 6, "global-coex-3_5-1.json"),
        ("Asymmetric S-I (1/5, 1, 1/200)", sp.Rational(1, 5), 1, sp.Rational(1, 200), "NON_AXIS_OPTIMAL", 4, "global-asym-1_5-1.json"),
        ("I > 1 duality (4/5, 5, 1/100)", sp.Rational(4, 5), 5, sp.Rational(1, 100), "NON_AXIS_OPTIMAL", 2, "global-duality-4_5-5.json"),
        ("Algebraic S=1/sqrt(2), I=1/2, lam=1/50", 1 / sp.sqrt(2), sp.Rational(1, 2), sp.Rational(1, 50), "AXIS_ONLY_OPTIMAL", 2, None),
        ("Near S-II* <-> S-I transition (1/3, 1, 3987/1e6)", sp.Rational(1, 3), 1, sp.Rational(3987, 1000000), "NON_AXIS_OPTIMAL", None, "global-near-multiphase-1_3-1.json"),
    ]

    for name, Sv, Iv, lamv, exp_status, exp_mins, out_json in suite:
        t0 = time.monotonic()
        rep = cg.solve_certified(Sv, Iv, lamv)
        dt = time.monotonic() - t0
        mins = rep.get("global_minimizers", [])
        print(f"  [{name}] -> {rep['status']} ({dt:.2f}s) mins={len(mins)} cands={rep.get('candidate_local_minima_count', '-')}", flush=True)
        assert rep.get("certified") is True, f"{name} returned uncertified: {rep}"
        assert rep["status"] == exp_status, f"{name}: expected {exp_status}, got {rep['status']}"
        if exp_mins is not None:
            assert len(mins) == exp_mins, f"{name}: expected {exp_mins} mins, got {len(mins)}"
        if name.startswith("Near S-II*"):
            assert len(mins) == 4 and mins[0]["symmetric"] is False, "At 3987/1e6, asymmetric S-I must beat symmetric S-II*"
            sym_cands = [c for c in ee.symmetric_exact_candidates(Sv, Iv, lamv) if c.get("feasible")]
            assert len(sym_cands) >= 1, "Expected feasible symmetric S-II* phase near transition"
            env_near = ac.ExactAlgebraicEnv.from_inputs(Sv, Iv, lamv)
            winner_iv = arb(mins[0]["L_interval"])
            assert sym_cands[0]["value_spec"].to_arb(env_near, dps=60) > winner_iv, "Expected S-II* > S-I at lam=3987/1e6"
        chk = cgc.verify_global_certificate(rep)
        assert chk["verified"] is True, f"Replay check failed on {name}: {chk}"
        if out_json is not None:
            out_path = cert_dir / out_json
            out_path.write_text(json.dumps(rep, indent=2), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, str(ROOT / "experiments" / "check_global_certificate.py"), str(out_path)],
                check=True,
                capture_output=True,
                text=True,
            )
            cli_chk = json.loads(proc.stdout)
            assert cli_chk["verified"] is True
            print(f"    saved & CLI-replayed {out_path.name}: {cli_chk}", flush=True)

    # Also prove certified IVT coexistence between S-II* and S-I on (1/3, 1):
    # Test lam=3/1000 (S-II* strictly beats S-I) vs lam=5/1000 (S-I strictly beats S-II*)
    print("=== [4/4] Multi-Phase IVT Transition (S=1/3, I=1) & Coexistence Logic ===", flush=True)
    rep_lo = cg.solve_certified(sp.Rational(1, 3), 1, sp.Rational(3, 1000))
    rep_hi = cg.solve_certified(sp.Rational(1, 3), 1, sp.Rational(5, 1000))
    assert rep_lo["status"] == "NON_AXIS_OPTIMAL" and cgc.verify_global_certificate(rep_lo)["verified"]
    assert rep_hi["status"] == "NON_AXIS_OPTIMAL" and cgc.verify_global_certificate(rep_hi)["verified"]
    assert rep_lo["global_minimizers"][0]["symmetric"] is True, "At lam=0.003, S-II* (symmetric) must dominate"
    assert rep_hi["global_minimizers"][0]["symmetric"] is False, "At lam=0.005, S-I (asymmetric) must dominate"
    print("  Verified exact phase flip: symmetric S-II* at lam=3/1000 -> asymmetric S-I at lam=5/1000 (< 1/9)", flush=True)
    print("ALL PHASE 2 CHECKS PASSED", flush=True)


if __name__ == "__main__":
    test_task21_truncated_power()
    test_task23_degeneracies()
    test_global_solver_and_certificates()
