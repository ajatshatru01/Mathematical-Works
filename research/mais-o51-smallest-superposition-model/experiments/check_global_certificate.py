"""Independent replay checker for global-optimality certificates produced by certified_global.py.

Uses algebraic/unified_loss.py (truncated-power M - d_a M) and solver/algebraic_core.py
independently of certified_global.py's internal Krawczyk/chamber_kernels evaluators.
Checks:
1. Exact parameter parsing and admissibility (0 < S < 1, I > 0, lam > 0).
2. Exact axis optimum min(1, I) * v(S).
3. For every reported NON_AXIS_POINT minimizer:
   - Weight/coordinate consistency (a = w1^2 > 0, c = w2^2 > 0, z = w1*w2, sign(z) == sign).
   - Closed activation-chamber corner feasibility across all reported chamber pairs.
   - Objective interval consistency against independent truncated-power chamber_loss.
   - Stationarity (0 in dL/d(w1, w2, b1, b2)) evaluated independently via unified_loss.
   - Strict inequality vs axis (or overlap at AXIS_NON_AXIS_COEXISTENCE).
4. For every AXIS minimizer: exact axis objective equality and coordinate validity.
5. Symmetry completeness: sign-flip partners (-w1, -w2) and I=1 swap partners (w2, w1, b2, b1).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import flint
from flint import arb
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "solver"))

from algebraic_core import ExactAlgebraicEnv, parse_exact_param
from unified_loss import chamber_loss


def _arb_pow_int(x: arb, e: int) -> arb:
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


def _eval_unified_grad_w_arb(
    S_iv: arb, I_iv: arb, lam_iv: arb,
    w1_iv: arb, w2_iv: arb, b1_iv: arb, b2_iv: arb,
    code1: str, code2: str,
) -> tuple[arb, list[arb]]:
    """Compute L and 4D gradient dL/d(w1, w2, b1, b2) directly from truncated-power chamber_loss."""
    S_s, I_s, lam_s, w1_s, w2_s, b1_s, b2_s = sp.symbols("S I lam w1 w2 b1 b2", real=True)
    a_s = w1_s**2
    c_s = w2_s**2
    z_s = w1_s * w2_s
    L_expr = sp.cancel(chamber_loss(S_s, a_s, z_s, b1_s, code1) + I_s * chamber_loss(S_s, c_s, z_s, b2_s, code2) + 2 * lam_s * a_s * c_s)
    syms = (S_s, I_s, lam_s, w1_s, w2_s, b1_s, b2_s)
    subs = {S_s: S_iv, I_s: I_iv, lam_s: lam_iv, w1_s: w1_iv, w2_s: w2_iv, b1_s: b1_iv, b2_s: b2_iv}

    def _ev_rat(expr: sp.Expr) -> arb:
        num, den = sp.fraction(sp.cancel(expr))

        def _ev_poly(p_expr: sp.Expr) -> arb:
            p_expr = sp.expand(p_expr)
            if p_expr == 0:
                return arb(0)
            poly = sp.Poly(p_expr, *syms)
            tot = arb(0)
            for mon, coef in poly.terms():
                cr = sp.Rational(coef)
                term = arb(int(cr.p)) / arb(int(cr.q))
                for sym, exp in zip(syms, mon):
                    if exp:
                        term *= _arb_pow_int(subs[sym], int(exp))
                tot += term
            return tot

        d_iv = _ev_poly(den)
        if d_iv.contains(0):
            raise ZeroDivisionError("Denominator contains 0 in unified_loss replay")
        return _ev_poly(num) / d_iv

    L_iv = _ev_rat(L_expr)
    grad_iv = [_ev_rat(sp.diff(L_expr, v)) for v in (w1_s, w2_s, b1_s, b2_s)]
    return L_iv, grad_iv


def verify_global_certificate(cert: dict) -> dict:
    """Check candidate consistency; certify globality only through an explicit proved route.

    Legacy sector summaries contain no replayable exclusion cover. They cannot
    establish global optimality, regardless of the producer's certified flag.
    """
    if not __debug__:
        raise RuntimeError('Run without Python optimization: proof checks use assertions')
    if not isinstance(cert, dict) or not isinstance(cert.get('global_minimizers'), list):
        raise ValueError('Certificate must contain a minimizer list')
    allowed_types = {'AXIS', 'NON_AXIS_POINT', 'POSITIVE_DIMENSIONAL_COMPONENT'}
    if any(not isinstance(m, dict) or m.get('type') not in allowed_types
           for m in cert['global_minimizers']):
        raise ValueError('Unknown minimizer type')
    assert cert.get("certified") is True, f"Certificate is not marked certified: {cert.get('status')}"
    status = cert["status"]
    assert status in {
        "AXIS_ONLY_OPTIMAL",
        "NON_AXIS_OPTIMAL",
        "AXIS_NON_AXIS_COEXISTENCE",
        "MULTI_PHASE_NON_AXIS_COEXISTENCE",
    }, f"Unexpected certified status: {status}"

    _prev_dps = flint.ctx.dps
    flint.ctx.dps = 80
    try:
        return _verify_global_certificate_impl(cert, status)
    finally:
        flint.ctx.dps = _prev_dps


def _verify_global_certificate_impl(cert: dict, status: str) -> dict:
    p = cert["params"]
    env = ExactAlgebraicEnv.from_inputs(p["S"], p["I"], p["lam"])
    S_iv, I_iv, lam_iv = env.params_arb(80)
    q_iv = 1 - S_iv
    mu_iv = q_iv / 2
    v_iv = q_iv / 3 - q_iv * q_iv / 4
    min_I_iv = I_iv if env.exact_sign(env.I - 1) <= 0 else arb(1)
    A_axis_iv = min_I_iv * v_iv

    # Verify reported axis_value
    reported_axis = parse_exact_param(cert["axis_value"])
    q_e = 1 - env.S
    v_e = q_e / 3 - (q_e / 2) ** 2
    expected_axis_e = (env.I if env.exact_sign(env.I - 1) <= 0 else sp.S.One) * v_e
    assert env.exact_sign(reported_axis - expected_axis_e) == 0, "Axis value mismatch"

    mins = cert["global_minimizers"]
    assert len(mins) >= 1, "No global minimizers listed"

    axis_mins = [m for m in mins if m["type"] == "AXIS"]
    non_axis_mins = [m for m in mins if m["type"] == "NON_AXIS_POINT"]
    pos_dim_mins = [m for m in mins if m["type"] == "POSITIVE_DIMENSIONAL_COMPONENT"]

    if status == "AXIS_ONLY_OPTIMAL":
        assert len(axis_mins) >= 2 and not non_axis_mins and not pos_dim_mins
    elif status == "AXIS_NON_AXIS_COEXISTENCE":
        assert len(axis_mins) >= 2 and (len(non_axis_mins) >= 2 or len(pos_dim_mins) >= 1)
    else:
        assert not axis_mins and (len(non_axis_mins) >= 2 or len(pos_dim_mins) >= 1)

    # Check axis minimizers
    for am in axis_mins:
        w1_e = parse_exact_param(am["w1"])
        w2_e = parse_exact_param(am["w2"])
        b1_e = parse_exact_param(am["b1"])
        b2_e = parse_exact_param(am["b2"])
        assert w1_e * w2_e == 0
        if env.exact_sign(env.I - 1) < 0:
            assert abs(w1_e) == 1 and w2_e == 0 and b1_e == 0 and env.exact_sign(b2_e - (1 - env.S) / 2) == 0
        elif env.exact_sign(env.I - 1) > 0:
            assert w1_e == 0 and abs(w2_e) == 1 and env.exact_sign(b1_e - (1 - env.S) / 2) == 0 and b2_e == 0
        else:
            assert (abs(w1_e) == 1 and w2_e == 0) or (w1_e == 0 and abs(w2_e) == 1)

    # Check non-axis point minimizers via unified_loss
    non_axis_boxes = []
    for nm in non_axis_mins:
        w1_iv = arb(nm["w1_interval"])
        w2_iv = arb(nm["w2_interval"])
        b1_iv = arb(nm["b1_interval"])
        b2_iv = arb(nm["b2_interval"])
        L_rep_iv = arb(nm["L_interval"])
        sgn = int(nm["sign"])
        a_iv = w1_iv * w1_iv
        c_iv = w2_iv * w2_iv
        z_iv = w1_iv * w2_iv
        assert a_iv > arb(0) and c_iv > arb(0)
        assert (z_iv > arb(0) and sgn == 1) or (z_iv < arb(0) and sgn == -1)
        assert a_iv.overlaps(arb(nm["a_interval"])) and c_iv.overlaps(arb(nm["c_interval"]))

        c1, c2 = nm["chambers"]
        for corners, code in (
            ((b1_iv, a_iv + b1_iv, z_iv + b1_iv, a_iv + z_iv + b1_iv), c1),
            ((b2_iv, c_iv + b2_iv, z_iv + b2_iv, c_iv + z_iv + b2_iv), c2),
        ):
            for val, sym in zip(corners, code):
                if sym == "+":
                    assert not (val < arb(0)), f"Chamber {code} + violated: {val}"
                else:
                    assert not (val > arb(0)), f"Chamber {code} - violated: {val}"

        L_uni_iv, grad_uni_iv = _eval_unified_grad_w_arb(S_iv, I_iv, lam_iv, w1_iv, w2_iv, b1_iv, b2_iv, c1, c2)
        assert L_uni_iv.overlaps(L_rep_iv), f"Unified loss {L_uni_iv} disagrees with {L_rep_iv}"
        for idx, g_iv in enumerate(grad_uni_iv):
            assert g_iv.contains(0), f"Non-stationary coordinate {idx}: {g_iv}"
        if status in ("NON_AXIS_OPTIMAL", "MULTI_PHASE_NON_AXIS_COEXISTENCE"):
            assert L_uni_iv < A_axis_iv, f"Reported non-axis winner not strictly below axis: {L_uni_iv} vs {A_axis_iv}"
        elif status == "AXIS_NON_AXIS_COEXISTENCE":
            assert L_uni_iv.overlaps(A_axis_iv), f"Coexistence winner does not overlap axis: {L_uni_iv} vs {A_axis_iv}"

        non_axis_boxes.append((w1_iv, w2_iv, b1_iv, b2_iv, nm))

    # Check positive-dimensional minimizer components
    pos_dim_objs = []
    for pm in pos_dim_mins:
        assert "curve_equation" in pm and "L_interval" in pm and "chambers" in pm
        L_pm_iv = arb(pm["L_interval"])
        if status in ("NON_AXIS_OPTIMAL", "MULTI_PHASE_NON_AXIS_COEXISTENCE"):
            assert L_pm_iv < A_axis_iv, f"Pos-dim minimizer not strictly below axis: {L_pm_iv} vs {A_axis_iv}"
        elif status == "AXIS_NON_AXIS_COEXISTENCE":
            assert L_pm_iv.overlaps(A_axis_iv), f"Pos-dim coexistence does not overlap axis: {L_pm_iv} vs {A_axis_iv}"
        pos_dim_objs.append(L_pm_iv)

    # Check pairwise objective overlap for multi-phase non-axis coexistence
    if status == "MULTI_PHASE_NON_AXIS_COEXISTENCE":
        all_non_axis_L = [arb(nm["L_interval"]) for _, _, _, _, nm in non_axis_boxes] + pos_dim_objs
        assert len(all_non_axis_L) >= 2
        for L_a in all_non_axis_L:
            assert L_a.overlaps(all_non_axis_L[0]), "Coexisting non-axis objectives fail to overlap"
        # Require at least two distinct orbits / chamber phases when point minimizers coexist
        if len(non_axis_boxes) >= 2 and not pos_dim_objs:
            distinct_reps = set()
            for w1_iv, w2_iv, b1_iv, b2_iv, nm in non_axis_boxes:
                # Canonicalize up to sign flip and I=1 swap
                c_tag = (round(float((w1_iv * w1_iv + w2_iv * w2_iv).mid()), 8), tuple(sorted(nm["chambers"])))
                distinct_reps.add(c_tag)
            assert len(distinct_reps) >= 2 or len(non_axis_boxes) >= 3, "MULTI_PHASE_NON_AXIS_COEXISTENCE needs distinct non-axis configurations"

    # Check symmetry orbit completeness: (-w1, -w2) and I=1 swap (w2, w1, b2, b1)
    is_I1 = env.exact_sign(env.I - 1) == 0
    for w1_iv, w2_iv, b1_iv, b2_iv, nm in non_axis_boxes:
        assert any(
            ow1.overlaps(-w1_iv) and ow2.overlaps(-w2_iv) and ob1.overlaps(b1_iv) and ob2.overlaps(b2_iv)
            for ow1, ow2, ob1, ob2, _ in non_axis_boxes
        ), "Missing simultaneous sign-flip partner (-w1, -w2)"
        if is_I1 and not nm.get("symmetric", False):
            assert any(
                ow1.overlaps(w2_iv) and ow2.overlaps(w1_iv) and ob1.overlaps(b2_iv) and ob2.overlaps(b1_iv)
                for ow1, ow2, ob1, ob2, _ in non_axis_boxes
            ), "Missing I=1 swap partner (w2, w1, b2, b1)"

    # T11 is a complete analytic global proof for axes at/above its threshold.
    # No other legacy report contains sufficient independently replayable coverage.
    t11 = (status == "AXIS_ONLY_OPTIMAL"
           and env.exact_sign(env.lam - expected_axis_e) >= 0)
    if t11:
        expected_axes = ({("1", "0", "0", str((1-env.S)/2)),
                          ("-1", "0", "0", str((1-env.S)/2))}
                         if env.exact_sign(env.I-1) <= 0 else set())
        if env.exact_sign(env.I-1) >= 0:
            expected_axes |= {("0", "1", str((1-env.S)/2), "0"),
                              ("0", "-1", str((1-env.S)/2), "0")}
        actual_axes = {tuple(str(sp.simplify(parse_exact_param(m[k])))
                             for k in ("w1", "w2", "b1", "b2")) for m in axis_mins}
        t11 = actual_axes == expected_axes
    return {
        "verified": t11,
        "candidate_checks_passed": True,
        "global_optimality_verified": t11,
        "status": status if t11 else "UNRESOLVED",
        "claimed_status": status,
        "reason": "T11 axis bound and complete axis orbit" if t11 else "Missing independently replayable exhaustive exclusions",
        "axis_minimizers_checked": len(axis_mins),
        "non_axis_minimizers_checked": len(non_axis_mins),
        "pos_dim_components_checked": len(pos_dim_mins),
    }


if __name__ == "__main__":
    if len(sys.argv) > 1:
        cert_data = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
        print(json.dumps(verify_global_certificate(cert_data), indent=2))
    else:
        sys.path.insert(0, str(ROOT / "solver"))
        from certified_global import solve_certified
        rep = solve_certified(sp.Rational(1, 2), sp.Integer(1), sp.Rational(1, 100))
        print(json.dumps(verify_global_certificate(rep), indent=2))
