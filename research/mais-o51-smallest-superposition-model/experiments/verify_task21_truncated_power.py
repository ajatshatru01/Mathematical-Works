"""Independent Task 2.1 verification of the truncated-power representation.

Directly computes M(a, z, b) = E[(aX + zY + b)_+^2] and F_S(a, z, b) = E[(X - (aX + zY + b)_+)^2]
from piecewise 1D and 2D Lebesgue integrals over [0, 1] and [0, 1]^2 across all 12 open chambers
(both interference signs and both magnitude orderings a > |z| and a < |z|), verifies the
truncated-power identity and F_S = q/3 + M - d_a M symbolically, cross-checks all kernels
in algebraic/chamber_kernels.py and experiments/algebraic_candidates.py (values, gradients,
Hessians, bias polynomial coefficients), verifies C^1 continuity across all chamber interfaces
(including coincident-corner interfaces a = |z|), and verifies all axis limits (z -> 0^+, z -> 0^-,
a -> 0^+, and (a, z) -> (0, 0)).
"""
from __future__ import annotations

import sys
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "experiments"))

from unified_loss import (
    chamber_moment,
    chamber_loss,
    truncated_power_M,
    scalar_loss_z0,
    scalar_loss_a0,
    scalar_loss_00,
    exact_loss_all_regimes,
)
from chamber_kernels import (
    CHAMBER_F,
    CHAMBER_GRAD,
    CHAMBER_HESS,
    CHAMBER_F_B_COEFFS,
    CHAMBER_DFB_B_COEFFS,
    POSITIVE_CODES,
    NEGATIVE_CODES,
)
from algebraic_candidates import chamber_F as cand_chamber_F


def _direct_1d_moments(alpha: sp.Expr, b: sp.Expr, low_pos: bool, high_pos: bool, x: sp.Symbol) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    """Compute int_0^1 (alpha*x + b)_+^2 dx, int_0^1 x*(alpha*x + b)_+ dx, and int_0^1 (x - (alpha*x+b)_+)^2 dx."""
    if low_pos and high_pos:
        m2 = sp.integrate((alpha * x + b) ** 2, (x, 0, 1))
        mx = sp.integrate(x * (alpha * x + b), (x, 0, 1))
        loss = sp.integrate((x - (alpha * x + b)) ** 2, (x, 0, 1))
        return m2, mx, loss
    if (not low_pos) and (not high_pos):
        return sp.S.Zero, sp.S.Zero, sp.Rational(1, 3)
    xc = -b / alpha
    if (not low_pos) and high_pos:
        m2 = sp.integrate((alpha * x + b) ** 2, (x, xc, 1))
        mx = sp.integrate(x * (alpha * x + b), (x, xc, 1))
        loss = sp.integrate(x**2, (x, 0, xc)) + sp.integrate((x - (alpha * x + b)) ** 2, (x, xc, 1))
        return m2, mx, loss
    # low_pos and not high_pos (occurs only when alpha < 0, i.e., z < 0 along y-edge)
    m2 = sp.integrate((alpha * x + b) ** 2, (x, 0, xc))
    mx = sp.integrate(x * (alpha * x + b), (x, 0, xc))
    loss = sp.integrate((x - (alpha * x + b)) ** 2, (x, 0, xc)) + sp.integrate(x**2, (x, xc, 1))
    return m2, mx, loss


def _direct_square_piecewise(a: sp.Expr, z: sp.Expr, b: sp.Expr, sign: int, code: str, x: sp.Symbol, y: sp.Symbol) -> tuple[sp.Expr, sp.Expr]:
    """Compute exact int_0^1 int_0^1 (a*x + z*y + b)_+^2 dy dx and (x - (a*x + z*y + b)_+)^2 dy dx."""
    if code == "----":
        return sp.S.Zero, sp.Rational(1, 3)
    if code == "++++":
        m2 = sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, 1)), (x, 0, 1))
        fl = sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, 1)), (x, 0, 1))
        return m2, fl

    x0 = -b / a
    x1 = -(b + z) / a
    yc = -(a * x + b) / z

    if sign > 0:
        # z > 0, so x1 < x0 and y_cut = -(a*x + b)/z is decreasing in x; active y is [yc, 1]
        if code == "---+":
            # 0 < x1 < 1 < x0
            m2 = sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, yc, 1)), (x, x1, 1))
            fl = (
                sp.integrate(x**2, (x, 0, x1))
                + sp.integrate(sp.integrate(x**2, (y, 0, yc)) + sp.integrate((x - (a * x + z * y + b)) ** 2, (y, yc, 1)), (x, x1, 1))
            )
            return m2, fl
        if code == "--++":
            # x1 < 0 < 1 < x0 (z > a)
            m2 = sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, yc, 1)), (x, 0, 1))
            fl = sp.integrate(sp.integrate(x**2, (y, 0, yc)) + sp.integrate((x - (a * x + z * y + b)) ** 2, (y, yc, 1)), (x, 0, 1))
            return m2, fl
        if code == "-+-+":
            # 0 < x1 < x0 < 1 (a > z)
            m2 = (
                sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, yc, 1)), (x, x1, x0))
                + sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, 1)), (x, x0, 1))
            )
            fl = (
                sp.integrate(x**2, (x, 0, x1))
                + sp.integrate(sp.integrate(x**2, (y, 0, yc)) + sp.integrate((x - (a * x + z * y + b)) ** 2, (y, yc, 1)), (x, x1, x0))
                + sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, 1)), (x, x0, 1))
            )
            return m2, fl
        if code == "-+++":
            # x1 < 0 < x0 < 1
            m2 = (
                sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, yc, 1)), (x, 0, x0))
                + sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, 1)), (x, x0, 1))
            )
            fl = (
                sp.integrate(sp.integrate(x**2, (y, 0, yc)) + sp.integrate((x - (a * x + z * y + b)) ** 2, (y, yc, 1)), (x, 0, x0))
                + sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, 1)), (x, x0, 1))
            )
            return m2, fl
    else:
        # z < 0, so x0 < x1 and active y is [0, yc]
        if code == "-+--":
            # 0 < x0 < 1 < x1
            m2 = sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, yc)), (x, x0, 1))
            fl = (
                sp.integrate(x**2, (x, 0, x0))
                + sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, yc)) + sp.integrate(x**2, (y, yc, 1)), (x, x0, 1))
            )
            return m2, fl
        if code == "++--":
            # x0 < 0 < 1 < x1 (a < -z)
            m2 = sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, yc)), (x, 0, 1))
            fl = sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, yc)) + sp.integrate(x**2, (y, yc, 1)), (x, 0, 1))
            return m2, fl
        if code == "-+-+":
            # 0 < x0 < x1 < 1 (a > -z)
            m2 = (
                sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, yc)), (x, x0, x1))
                + sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, 1)), (x, x1, 1))
            )
            fl = (
                sp.integrate(x**2, (x, 0, x0))
                + sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, yc)) + sp.integrate(x**2, (y, yc, 1)), (x, x0, x1))
                + sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, 1)), (x, x1, 1))
            )
            return m2, fl
        if code == "++-+":
            # x0 < 0 < x1 < 1
            m2 = (
                sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, yc)), (x, 0, x1))
                + sp.integrate(sp.integrate((a * x + z * y + b) ** 2, (y, 0, 1)), (x, x1, 1))
            )
            fl = (
                sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, yc)) + sp.integrate(x**2, (y, yc, 1)), (x, 0, x1))
                + sp.integrate(sp.integrate((x - (a * x + z * y + b)) ** 2, (y, 0, 1)), (x, x1, 1))
            )
            return m2, fl
    raise ValueError(f"Unexpected sign={sign}, code={code}")


def verify_direct_integrals() -> None:
    S = sp.Symbol("S", real=True)
    a = sp.Symbol("a", positive=True)
    z = sp.Symbol("z", nonzero=True, real=True)
    b, x, y = sp.symbols("b x y", real=True)
    q = 1 - S

    all_12 = [(1, c) for c in POSITIVE_CODES] + [(-1, c) for c in NEGATIVE_CODES]
    assert len(all_12) == 12
    for sign, code in all_12:
        atom_m2 = S**2 * (b**2 if code[0] == "+" else sp.S.Zero)
        atom_fl = atom_m2
        ex_m2, _, ex_fl = _direct_1d_moments(a, b, code[0] == "+", code[1] == "+", x)
        ey_m2, _, _ = _direct_1d_moments(z, b, code[0] == "+", code[2] == "+", y)
        sq_m2, sq_fl = _direct_square_piecewise(a, z, b, sign, code, x, y)

        M_direct = atom_m2 + S * q * ex_m2 + S * q * ey_m2 + q**2 * sq_m2
        F_direct = atom_fl + q * S * ex_fl + S * q * ey_m2 + q**2 * sq_fl

        M_trunc = chamber_moment(S, a, z, b, code)
        F_trunc = chamber_loss(S, a, z, b, code)

        assert sp.cancel(M_direct - M_trunc) == 0, f"M mismatch for sign={sign}, code={code}"
        assert sp.cancel(F_direct - F_trunc) == 0, f"F mismatch for sign={sign}, code={code}"
    print("PASS [1/5]: Direct piecewise 1D/2D Lebesgue integrals match truncated-power M and F=q/3+M-d_a M across all 12 chambers")


def verify_chamber_kernels_and_candidates() -> None:
    S, a, z, b = sp.symbols("S a z b", real=True)
    all_codes = sorted(set(POSITIVE_CODES + NEGATIVE_CODES))
    assert len(all_codes) == 9
    for code in all_codes:
        F_ref = chamber_loss(S, a, z, b, code)
        F_cand = cand_chamber_F(S, a, z, b, code)
        assert sp.cancel(F_ref - F_cand) == 0, f"algebraic_candidates mismatch for {code}"
        if code == "----":
            assert sp.cancel(F_ref - (1 - S) / 3) == 0
            continue
        assert sp.cancel(CHAMBER_F[code](S, a, z, b) - F_ref) == 0, f"CHAMBER_F mismatch for {code}"
        d_vars = (a, z, b)
        for idx, v in enumerate(d_vars):
            assert sp.cancel(CHAMBER_GRAD[code][idx](S, a, z, b) - sp.diff(F_ref, v)) == 0, f"CHAMBER_GRAD[{idx}] mismatch for {code}"
        hess_pairs = [(a, a), (a, z), (a, b), (z, z), (z, b), (b, b)]
        hess_vals = CHAMBER_HESS[code](S, a, z, b)
        for idx, (v1, v2) in enumerate(hess_pairs):
            assert sp.cancel(hess_vals[idx] - sp.diff(F_ref, v1, v2)) == 0, f"CHAMBER_HESS[{idx}] mismatch for {code}"
        poly_F = sp.Poly(sp.expand(F_ref), b)
        coeffs_F = CHAMBER_F_B_COEFFS[code](S, a, z)
        assert len(coeffs_F) == poly_F.degree() + 1
        for deg, c_val in enumerate(coeffs_F):
            assert sp.cancel(c_val - poly_F.coeff_monomial(b**deg)) == 0, f"F_B_COEFFS deg {deg} mismatch for {code}"
        poly_dF = sp.Poly(sp.expand(sp.diff(F_ref, b)), b)
        coeffs_dF = CHAMBER_DFB_B_COEFFS[code](S, a, z)
        assert len(coeffs_dF) == poly_dF.degree() + 1
        for deg, c_val in enumerate(coeffs_dF):
            assert sp.cancel(c_val - poly_dF.coeff_monomial(b**deg)) == 0, f"DFB_B_COEFFS deg {deg} mismatch for {code}"
    print("PASS [2/5]: All CHAMBER_F, CHAMBER_GRAD, CHAMBER_HESS, B-coeffs, and algebraic_candidates match truncated-power representation")


def verify_all_interfaces() -> None:
    S, a, z, b = sp.symbols("S a z b", real=True)
    # Single-corner transitions: for both signs and both orderings a > |z|, a < |z|, and coincident a = |z|
    # Positive z:
    pos_sequences = [
        ("a>z", [("----", -a - z, "---+"), ("---+", -a, "-+-+"), ("-+-+", -z, "-+++"), ("-+++", sp.S.Zero, "++++")]),
        ("a<z", [("----", -a - z, "---+"), ("---+", -z, "--++"), ("--++", -a, "-+++"), ("-+++", sp.S.Zero, "++++")]),
        ("a=z", [("----", -2 * a, "---+"), ("---+", -a, "-+++"), ("-+++", sp.S.Zero, "++++")]),
    ]
    for label, seq in pos_sequences:
        subs_extra = {z: a} if label == "a=z" else {}
        for c_left, b_knot, c_right in seq:
            Fl = chamber_loss(S, a, z, b, c_left).subs(subs_extra)
            Fr = chamber_loss(S, a, z, b, c_right).subs(subs_extra)
            Ml = chamber_moment(S, a, z, b, c_left).subs(subs_extra)
            Mr = chamber_moment(S, a, z, b, c_right).subs(subs_extra)
            bk = b_knot.subs(subs_extra)
            assert sp.cancel((Ml - Mr).subs(b, bk)) == 0, f"M discontinuity {label} {c_left}->{c_right}"
            assert sp.cancel((Fl - Fr).subs(b, bk)) == 0, f"F discontinuity {label} {c_left}->{c_right}"
            for v in (a, z, b):
                assert sp.cancel((sp.diff(chamber_loss(S, a, z, b, c_left), v) - sp.diff(chamber_loss(S, a, z, b, c_right), v)).subs(subs_extra).subs(b, bk)) == 0, f"d_{v} discontinuity {label} {c_left}->{c_right}"
    # Negative z (z = -beta):
    beta = sp.Symbol("beta", positive=True)
    neg_sequences = [
        ("a>beta", [("----", -a, "-+--"), ("-+--", -a + beta, "-+-+"), ("-+-+", sp.S.Zero, "++-+"), ("++-+", beta, "++++")]),
        ("a<beta", [("----", -a, "-+--"), ("-+--", sp.S.Zero, "++--"), ("++--", -a + beta, "++-+"), ("++-+", beta, "++++")]),
        ("a=beta", [("----", -a, "-+--"), ("-+--", sp.S.Zero, "++-+"), ("++-+", a, "++++")]),
    ]
    for label, seq in neg_sequences:
        subs_extra = {z: -a} if label == "a=beta" else {z: -beta}
        for c_left, b_knot, c_right in seq:
            Fl = chamber_loss(S, a, z, b, c_left).subs(subs_extra)
            Fr = chamber_loss(S, a, z, b, c_right).subs(subs_extra)
            Ml = chamber_moment(S, a, z, b, c_left).subs(subs_extra)
            Mr = chamber_moment(S, a, z, b, c_right).subs(subs_extra)
            bk = b_knot.subs(subs_extra)
            assert sp.cancel((Ml - Mr).subs(b, bk)) == 0, f"M discontinuity {label} {c_left}->{c_right}"
            assert sp.cancel((Fl - Fr).subs(b, bk)) == 0, f"F discontinuity {label} {c_left}->{c_right}"
            for v in (a, z, b):
                assert sp.cancel((sp.diff(chamber_loss(S, a, z, b, c_left), v) - sp.diff(chamber_loss(S, a, z, b, c_right), v)).subs(subs_extra).subs(b, bk)) == 0, f"d_{v} discontinuity {label} {c_left}->{c_right}"
    print("PASS [3/5]: M, F_S, and all first partial derivatives match across every single-corner and coincident-corner interface for both signs")


def verify_axis_limits() -> None:
    S, a, z, b, x, y = sp.symbols("S a z b x y", real=True)
    q = 1 - S
    mu = q / 2
    v = q / 3 - mu**2

    # 1. z -> 0+ and z -> 0- for a > 0 across all b regions (b < -a, -a < b < 0, b > 0, and interfaces b=-a, b=0)
    def scalar_H(alpha_v: sp.Expr, b_v: sp.Expr, reg: str) -> tuple[sp.Expr, sp.Expr]:
        if reg == "dead":
            return sp.S.Zero, q / 3
        if reg == "mid":
            m2 = S * 0 + q * sp.integrate((alpha_v * x + b_v) ** 2, (x, -b_v / alpha_v, 1))
            fl = q * (sp.integrate(x**2, (x, 0, -b_v / alpha_v)) + sp.integrate((x - (alpha_v * x + b_v)) ** 2, (x, -b_v / alpha_v, 1)))
            return m2, fl
        m2 = S * b_v**2 + q * sp.integrate((alpha_v * x + b_v) ** 2, (x, 0, 1))
        fl = S * b_v**2 + q * sp.integrate((x - (alpha_v * x + b_v)) ** 2, (x, 0, 1))
        return m2, fl

    # For z -> 0+: b < -a ('----' at b<-a, '---+'? wait: -a-z < b < -a collapses, while -a < b < -z is '-+-+' and -z < b < 0 is '-+++'; wait: for z -> 0+, b in (-a, 0) stays in '-+-+'!).
    # Wait: check both signs of z!
    # At b < -a: '----' for both z->0+ and z->0-.
    # At -a < b < 0: for small z>0, b+z < 0 too, so code is '-+-+'; for small z<0, b+a+z > 0 too, so code is '-+-+'.
    # At b > 0: for small z->0+ or z->0-, b+z > 0 too, so code is '++++'.
    # At interface b = 0: for z -> 0+, code is '-+++' (b=0, a>0, z>0, a+z>0); for z -> 0-, code is '++-+' (b=0, a>0, z<0, a+z>0)!
    # At interface b = -a: for z -> 0+, code is '---+' (b=-a, a+b=0, z+b<0, a+z+b=z>0); for z -> 0-, code is '-+--' (b=-a, a+b=0, z+b<0, a+z+b=z<0)!
    z0_cases = [
        ("dead", "----", None, "both"),
        ("mid", "-+-+", None, "both"),
        ("full", "++++", None, "both"),
        ("full", "-+++", sp.S.Zero, "+"),
        ("full", "++-+", sp.S.Zero, "-"),
        ("dead", "---+", -a, "+"),
        ("dead", "-+--", -a, "-"),
    ]
    for reg, code, b_sub, dir_spec in z0_cases:
        M_expr = chamber_moment(S, a, z, b, code)
        F_expr = chamber_loss(S, a, z, b, code)
        if b_sub is not None:
            M_expr = M_expr.subs(b, b_sub)
            F_expr = F_expr.subs(b, b_sub)
        M_ref, F_ref = scalar_H(a, b if b_sub is None else b_sub, reg)
        dirs = ("+", "-") if dir_spec == "both" else (dir_spec,)
        for d in dirs:
            assert sp.cancel(sp.limit(M_expr, z, 0, dir=d) - M_ref) == 0, f"z->0{d} M fail at {code}, b={b_sub}"
            assert sp.cancel(sp.limit(F_expr, z, 0, dir=d) - F_ref) == 0, f"z->0{d} F fail at {code}, b={b_sub}"

    # 2. a -> 0+ for z != 0:
    def scalar_a0(z_v: sp.Expr, b_v: sp.Expr, reg: str) -> tuple[sp.Expr, sp.Expr]:
        if reg == "dead":
            return sp.S.Zero, q / 3
        if reg == "mid_pos":
            # z > 0, -z < b < 0
            e1 = q * sp.integrate(z_v * y + b_v, (y, -b_v / z_v, 1))
            e2 = q * sp.integrate((z_v * y + b_v) ** 2, (y, -b_v / z_v, 1))
        elif reg == "mid_neg":
            # z < 0, 0 < b < -z
            e1 = S * b_v + q * sp.integrate(z_v * y + b_v, (y, 0, -b_v / z_v))
            e2 = S * b_v**2 + q * sp.integrate((z_v * y + b_v) ** 2, (y, 0, -b_v / z_v))
        else:
            e1 = S * b_v + q * sp.integrate(z_v * y + b_v, (y, 0, 1))
            e2 = S * b_v**2 + q * sp.integrate((z_v * y + b_v) ** 2, (y, 0, 1))
        return e2, v + e2 - 2 * mu * e1 + mu**2

    a0_cases = [
        ("dead", "----", None),
        ("mid_pos", "--++", None),
        ("full", "++++", None),
        ("mid_neg", "++--", None),
        ("full", "-+++", sp.S.Zero),  # z > 0, b = 0: (0, a, z, a+z) -> -+++ (or ++++)
        ("mid_neg", "++-+", -z),       # z < 0, b = -z: (-z, a-z, 0, a) -> ++-+
        ("dead", "---+", -z),          # z > 0, b = -z: (-z, a-z, 0, a) -> ---+ if a<z? Wait: a->0+, z>0, b=-z gives (-z, a-z, 0, a) = '--++'! Wait: at b=-z, (b, a+b, z+b, a+z+b) = (-z, a-z, 0, a) which is '--++' for a < z!
        ("dead", "-+--", sp.S.Zero),   # z < 0, b = 0: (0, a, z, a+z) -> '++--' when a < -z!
    ]
    # Replace last two with exact interface checks for a -> 0+:
    a0_cases = [
        ("dead", "----", None),
        ("mid_pos", "--++", None),
        ("full", "++++", None),
        ("mid_neg", "++--", None),
        ("full", "--++", sp.S.Zero),
        ("dead", "--++", -z),
        ("mid_neg", "++--", sp.S.Zero),
        ("full", "++--", -z),
    ]
    for reg, code, b_sub in a0_cases:
        M_expr = chamber_moment(S, a, z, b, code)
        F_expr = chamber_loss(S, a, z, b, code)
        if b_sub is not None:
            M_expr = M_expr.subs(b, b_sub)
            F_expr = F_expr.subs(b, b_sub)
        M_ref, F_ref = scalar_a0(z, b if b_sub is None else b_sub, reg)
        assert sp.cancel(sp.limit(M_expr, a, 0, dir="+") - M_ref) == 0, f"a->0+ M fail at {code}, b={b_sub}"
        assert sp.cancel(sp.limit(F_expr, a, 0, dir="+") - F_ref) == 0, f"a->0+ F fail at {code}, b={b_sub}"

    # 3. (a, z) -> (0, 0) limit:
    for code, is_pos in [("----", False), ("++++", True)]:
        F_expr = chamber_loss(S, a, z, b, code)
        F_00 = sp.limit(sp.limit(F_expr, a, 0, dir="+"), z, 0, dir="+")
        expected = q / 3 - q * (b if is_pos else 0) + (b if is_pos else 0) ** 2
        assert sp.cancel(F_00 - expected) == 0
    print("PASS [4/5]: All z -> 0^+/-, a -> 0^+, and (a, z) -> (0, 0) axis limits (including interfaces) verified symbolically")


def verify_rational_samples() -> None:
    from exact_phase_certificates import exact_F
    from algebraic_candidates import corner_values
    S_vals = [sp.Rational(1, 5), sp.Rational(1, 2), sp.Rational(4, 5)]
    for Sr in S_vals:
        for ar in (sp.Rational(1, 3), sp.Integer(1), sp.Rational(5, 3)):
            for zr in (sp.Rational(-2, 3), sp.Rational(-1, 3), sp.Rational(1, 3), sp.Rational(2, 3)):
                knots = sorted({0, -ar, -zr, -ar - zr})
                pts = [knots[0] - sp.Rational(1, 2)] + knots + [(u + v) / 2 for u, v in zip(knots, knots[1:])] + [knots[-1] + sp.Rational(1, 2)]
                for br in pts:
                    code = "".join("+" if u >= 0 else "-" for u in corner_values(ar, zr, br))
                    loss_val = chamber_loss(Sr, ar, zr, br, code)
                    assert sp.simplify(exact_loss_all_regimes(Sr, ar, zr, br) - loss_val) == 0
                    assert sp.simplify(truncated_power_M(Sr, ar, zr, br) - chamber_moment(Sr, ar, zr, br, code)) == 0
    # Direct exact_F (piecewise integration of Max) on representative sample covering all 12 chambers, interfaces, and axis limits
    x_s, y_s = sp.symbols("x_s y_s", real=True)
    rep_pts = [
        (sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(-2, 3), sp.Rational(1, 6)),   # ++--
        (sp.Rational(1, 2), sp.Rational(4, 3), sp.Rational(-2, 3), sp.Rational(1, 6)),   # ++-+
        (sp.Rational(1, 2), sp.Rational(4, 3), sp.Rational(-2, 3), sp.Rational(-1, 6)),  # -+-+ (z<0)
        (sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(-2, 3), sp.Rational(-1, 6)),  # -+--
        (sp.Rational(2, 5), sp.Rational(4, 3), sp.Rational(1, 2), sp.Rational(-1, 6)),   # -+++
        (sp.Rational(2, 5), sp.Rational(4, 3), sp.Rational(1, 2), sp.Rational(-1, 1)),   # -+-+ (z>0)
        (sp.Rational(2, 5), sp.Rational(1, 3), sp.Rational(2, 3), sp.Rational(-1, 2)),   # --++
        (sp.Rational(2, 5), sp.Rational(2, 3), sp.Rational(1, 2), sp.Rational(-1, 1)),   # ---+
        (sp.Rational(3, 4), sp.Integer(1), sp.Rational(-1, 2), sp.S.Zero),               # interface b=0
        (sp.Rational(3, 4), sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(-1, 2)),   # coincident interface a=z, b=-a
        (sp.Rational(1, 2), sp.Rational(2, 3), sp.S.Zero, sp.Rational(-1, 3)),           # axis z=0, a<1
        (sp.Rational(1, 2), sp.Rational(5, 3), sp.S.Zero, sp.Rational(-1, 3)),           # axis z=0, a>1
        (sp.Rational(1, 2), sp.S.Zero, sp.Rational(-1, 2), sp.Rational(1, 4)),           # axis a=0, z<0
        (sp.Rational(1, 2), sp.S.Zero, sp.Rational(1, 2), sp.Rational(-1, 4)),           # axis a=0, z>0
        (sp.Rational(1, 2), sp.S.Zero, sp.S.Zero, sp.Rational(1, 4)),                    # origin (0,0)
    ]
    for Sr, ar, zr, br in rep_pts:
        assert sp.simplify(exact_loss_all_regimes(Sr, ar, zr, br) - exact_F(Sr, ar, zr, br)) == 0
        if ar > 0 and zr != 0:
            q_r = 1 - Sr
            m_direct = (
                Sr**2 * sp.Max(br, 0) ** 2
                + Sr * q_r * sp.integrate(sp.Max(ar * x_s + br, 0) ** 2, (x_s, 0, 1))
                + Sr * q_r * sp.integrate(sp.Max(zr * y_s + br, 0) ** 2, (y_s, 0, 1))
                + q_r**2 * sp.integrate(sp.integrate(sp.Max(ar * x_s + zr * y_s + br, 0) ** 2, (y_s, 0, 1)), (x_s, 0, 1))
            )
            assert sp.simplify(truncated_power_M(Sr, ar, zr, br) - m_direct) == 0
    print("PASS [5/5]: Rational point cross-checks against direct SymPy exact_F and truncated_power_M (including interfaces and axis limits) passed")


if __name__ == "__main__":
    verify_direct_integrals()
    verify_chamber_kernels_and_candidates()
    verify_all_interfaces()
    verify_axis_limits()
    verify_rational_samples()
