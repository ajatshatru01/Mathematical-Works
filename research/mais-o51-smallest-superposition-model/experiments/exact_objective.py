"""Cancellation-free exact piecewise-quadratic evaluator and SymPy cross-check for MAIS-O51."""

from __future__ import annotations

import numpy as np
import sympy as sp


def _pos(u: float) -> float:
    return u if u > 0.0 else 0.0


def _clip_segment_1d(u0: float, u1: float) -> tuple[float, float] | None:
    """Return subinterval [t0, t1] subset [0, 1] where (1-t)*u0 + t*u1 >= 0."""
    if u0 >= 0.0 and u1 >= 0.0:
        return (0.0, 1.0)
    if u0 <= 0.0 and u1 <= 0.0:
        return None
    t_cross = u0 / (u0 - u1)
    t_cross = min(max(t_cross, 0.0), 1.0)
    if u0 >= 0.0:
        return (0.0, t_cross)
    return (t_cross, 1.0)


def _int_quad_1d(a: float, b: float, c_val_a: float, c_val_mid: float, c_val_b: float) -> float:
    """Simpson's rule on [a, b], exact for degree <= 3."""
    return (b - a) / 6.0 * (c_val_a + 4.0 * c_val_mid + c_val_b)


def exact_edge_y(beta: float, b: float) -> float:
    """Compute int_0^1 max(beta * y + b, 0)^2 dy exactly and nonnegatively."""
    seg = _clip_segment_1d(b, beta + b)
    if seg is None:
        return 0.0
    t0, t1 = seg
    if t1 <= t0:
        return 0.0
    tm = 0.5 * (t0 + t1)
    f0 = _pos(beta * t0 + b) ** 2
    fm = _pos(beta * tm + b) ** 2
    f1 = _pos(beta * t1 + b) ** 2
    return _int_quad_1d(t0, t1, f0, fm, f1)


def exact_edge_x(alpha: float, b: float) -> float:
    """Compute int_0^1 (x - max(alpha * x + b, 0))^2 dx exactly and nonnegatively."""
    seg_pos = _clip_segment_1d(b, alpha + b)
    if seg_pos is None:
        return 1.0 / 3.0
    t0, t1 = seg_pos
    total = 0.0
    # Inactive pieces: [0, t0] and [t1, 1]
    if t0 > 0.0:
        total += (t0 ** 3) / 3.0
    if t1 < 1.0:
        total += (1.0 - t1 ** 3) / 3.0
    # Active piece [t0, t1]
    if t1 > t0:
        tm = 0.5 * (t0 + t1)
        f0 = (t0 - (alpha * t0 + b)) ** 2
        fm = (tm - (alpha * tm + b)) ** 2
        f1 = (t1 - (alpha * t1 + b)) ** 2
        total += _int_quad_1d(t0, t1, f0, fm, f1)
    return total


def _clip_polygon_halfplane(
    poly: list[tuple[float, float]],
    alpha: float,
    beta: float,
    b: float,
    keep_positive: bool,
) -> list[tuple[float, float]]:
    """Sutherland-Hodgman clip of convex polygon against alpha*x + beta*y + b >= 0 (or <= 0)."""
    if not poly:
        return []
    sign = 1.0 if keep_positive else -1.0

    def val(pt: tuple[float, float]) -> float:
        return sign * (alpha * pt[0] + beta * pt[1] + b)

    out: list[tuple[float, float]] = []
    n = len(poly)
    for i in range(n):
        p0 = poly[i]
        p1 = poly[(i + 1) % n]
        v0 = val(p0)
        v1 = val(p1)
        in0 = v0 >= 0.0
        in1 = v1 >= 0.0
        if in0 and in1:
            out.append(p1)
        elif in0 and not in1:
            t = v0 / (v0 - v1)
            out.append((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])))
        elif not in0 and in1:
            t = v0 / (v0 - v1)
            out.append((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])))
            out.append(p1)
    return out


def _integrate_quadratic_on_convex_poly(poly: list[tuple[float, float]], fn) -> float:
    """Exact 3-edge-midpoint rule over triangulation of convex polygon (exact for deg <= 2)."""
    if len(poly) < 3:
        return 0.0
    p0 = poly[0]
    total = 0.0
    for i in range(1, len(poly) - 1):
        p1 = poly[i]
        p2 = poly[i + 1]
        area = 0.5 * abs((p1[0] - p0[0]) * (p2[1] - p0[1]) - (p1[1] - p0[1]) * (p2[0] - p0[0]))
        if area > 0.0:
            m01 = (0.5 * (p0[0] + p1[0]), 0.5 * (p0[1] + p1[1]))
            m12 = (0.5 * (p1[0] + p2[0]), 0.5 * (p1[1] + p2[1]))
            m20 = (0.5 * (p2[0] + p0[0]), 0.5 * (p2[1] + p0[1]))
            total += (area / 3.0) * (fn(m01[0], m01[1]) + fn(m12[0], m12[1]) + fn(m20[0], m20[1]))
    return total


_UNIT_SQUARE = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]


def exact_square(alpha: float, beta: float, b: float) -> float:
    """Compute int_0^1 int_0^1 (x - max(alpha*x + beta*y + b, 0))^2 dx dy cancellation-free."""
    poly_pos = _clip_polygon_halfplane(_UNIT_SQUARE, alpha, beta, b, keep_positive=True)
    poly_neg = _clip_polygon_halfplane(_UNIT_SQUARE, alpha, beta, b, keep_positive=False)
    val_pos = _integrate_quadratic_on_convex_poly(
        poly_pos, lambda x, y: (x - (alpha * x + beta * y + b)) ** 2
    )
    val_neg = _integrate_quadratic_on_convex_poly(poly_neg, lambda x, y: x * x)
    return val_pos + val_neg


def F_S(S: float, alpha: float, beta: float, b: float) -> float:
    """Exact expected reconstruction loss E[(X - ReLU(alpha*X + beta*Y + b))^2]."""
    q = 1.0 - S
    atom = (S * S) * (_pos(b) ** 2)
    ey = S * q * exact_edge_y(beta, b)
    ex = q * S * exact_edge_x(alpha, b)
    sq = q * q * exact_square(alpha, beta, b)
    return atom + ey + ex + sq


def objective(S: float, I: float, lam: float, w1: float, w2: float, b1: float, b2: float) -> float:
    a = w1 * w1
    c = w2 * w2
    z = w1 * w2
    return F_S(S, a, z, b1) + I * F_S(S, c, z, b2) + 2.0 * lam * a * c


def verify_against_sympy() -> None:
    x, y = sp.symbols("x y", real=True)
    cases = [
        (sp.Rational(1, 2), sp.Rational(9, 10), sp.Rational(-1, 3), sp.Rational(1, 10)),
        (sp.Rational(3, 5), sp.Rational(7, 10), sp.Rational(2, 5), sp.Rational(-3, 10)),
        (sp.Rational(3, 4), sp.Rational(4, 5), sp.Rational(-4, 5), sp.Rational(-1, 5)),
        (sp.Rational(1, 3), sp.Rational(0, 1), sp.Rational(0, 1), sp.Rational(1, 4)),
        (sp.Rational(2, 5), sp.Rational(1, 2), sp.Rational(-3, 2), sp.Rational(1, 2)),
        (sp.Rational(3, 10), sp.Rational(1, 10**8), sp.Rational(1, 10**8), sp.Rational(5, 4)),
        (sp.Rational(1, 5), sp.Rational(96, 100), sp.Rational(-7, 10**5), sp.Rational(-1, 10**3)),
    ]
    for S_r, a_r, z_r, b_r in cases:
        q_r = 1 - S_r
        expr_atom = S_r**2 * sp.Max(b_r, 0) ** 2
        expr_ey = S_r * q_r * sp.integrate(sp.Max(z_r * y + b_r, 0) ** 2, (y, 0, 1))
        expr_ex = q_r * S_r * sp.integrate((x - sp.Max(a_r * x + b_r, 0)) ** 2, (x, 0, 1))
        inner = sp.integrate((x - sp.Max(a_r * x + z_r * y + b_r, 0)) ** 2, (y, 0, 1))
        expr_sq = q_r**2 * sp.integrate(inner, (x, 0, 1))
        exact_val = float((expr_atom + expr_ey + expr_ex + expr_sq).evalf())
        fast_val = F_S(float(S_r), float(a_r), float(z_r), float(b_r))
        err = abs(exact_val - fast_val)
        print(f"Case (S={S_r}, a={a_r}, z={z_r}, b={b_r}): exact={exact_val:.15f}, fast={fast_val:.15f}, err={err:.2e}")
        assert err < 1e-13


if __name__ == "__main__":
    verify_against_sympy()
