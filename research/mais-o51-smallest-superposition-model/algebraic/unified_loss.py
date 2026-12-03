"""Independent truncated-power loss representation; exact SymPy arithmetic.

Provides:
- chamber_moment(S, a, z, b, code): closed-form truncated-power formula for M(a, z, b) = E[(aX+zY+b)_+^2] on a sign chamber
- chamber_loss(S, a, z, b, code): F_S(a, z, b) = (1-S)/3 + M - d_a M
- truncated_power_M(S, a, z, b): direct piecewise-exact evaluation of M(a, z, b) using T_k(x) = (x_+)^k
- scalar_loss_z0(S, a, b), scalar_loss_a0(S, z, b), scalar_loss_00(S, b): exact axis limits
- exact_loss(S, a, z, b) and exact_loss_all_regimes(S, a, z, b)
"""
from __future__ import annotations

import sympy as sp


def _pos_pow(x: sp.Expr, k: int) -> sp.Expr:
    """Truncated power T_k(x) = (max(x, 0))^k."""
    return sp.Max(x, 0) ** k


def truncated_power_M(S: sp.Expr, a: sp.Expr, z: sp.Expr, b: sp.Expr) -> sp.Expr:
    """Direct truncated-power formula for M(a, z, b) = E[(aX + zY + b)_+^2], a != 0, z != 0."""
    S, a, z, b = map(sp.sympify, (S, a, z, b))
    if a == 0 or z == 0:
        raise ValueError("truncated_power_M requires nonzero a and z.")
    q = 1 - S
    return (
        S**2 * _pos_pow(b, 2)
        + S * q * (_pos_pow(b + a, 3) - _pos_pow(b, 3)) / (3 * a)
        + S * q * (_pos_pow(b + z, 3) - _pos_pow(b, 3)) / (3 * z)
        + q**2 * (_pos_pow(b + a + z, 4) - _pos_pow(b + a, 4) - _pos_pow(b + z, 4) + _pos_pow(b, 4)) / (12 * a * z)
    )


def chamber_moment(S, a, z, b, code: str):
    q = 1 - S
    u = (b, b + a, b + z, b + a + z)

    def T(j, k):
        return u[j] ** k if code[j] == "+" else sp.S.Zero

    return (
        S**2 * T(0, 2)
        + S * q * (T(1, 3) - T(0, 3)) / (3 * a)
        + S * q * (T(2, 3) - T(0, 3)) / (3 * z)
        + q**2 * (T(3, 4) - T(1, 4) - T(2, 4) + T(0, 4)) / (12 * a * z)
    )


def chamber_loss(S, a, z, b, code: str):
    # Differentiate an independent signal symbol BEFORE evaluating numeric a.
    aa = sp.Dummy("signal", positive=True)
    moment = chamber_moment(S, aa, z, b, code)
    return sp.cancel(((1 - S) / 3 + moment - sp.diff(moment, aa)).subs(aa, a))


def scalar_loss_z0(S, a, b):
    """Exact limit F_S(a, 0, b) = H_a(b) for a > 0."""
    S, a, b = map(sp.sympify, (S, a, b))
    if a <= 0:
        raise ValueError("scalar_loss_z0 requires a > 0.")
    q = 1 - S
    mu = q / 2
    v = q / 3 - mu**2
    if b <= -a:
        return sp.cancel(q / 3)
    if b >= 0:
        s0 = (1 - a) * mu if a <= 1 else -a * (a - 1) / (a + 1)
        if a <= 1:
            return sp.cancel((1 - a) ** 2 * v + (b - s0) ** 2)
        return sp.cancel(S * b**2 + q * ((1 - a) ** 2 / 3 + (1 - a) * b + b**2))
    # -a < b < 0: exact integral over x in [-b/a, 1] + inactive [0, -b/a]
    xc = -b / a
    return sp.cancel(q * (xc**3 / 3 + ((1 - a - b) ** 3 - ((1 - a) * xc - b) ** 3) / (3 * (1 - a))) if a != 1 else q * (xc**3 / 3 + (1 - xc) * b**2))


def scalar_loss_a0(S, z, b):
    """Exact limit F_S(0, z, b) = v + E[((zY + b)_+ - mu)^2] for z != 0."""
    S, z, b = map(sp.sympify, (S, z, b))
    if z == 0:
        raise ValueError("scalar_loss_a0 requires z != 0.")
    q = 1 - S
    mu = q / 2
    v = q / 3 - mu**2
    if z > 0:
        if b >= 0:
            e1 = S * b + q * (z / 2 + b)
            e2 = S * b**2 + q * ((b + z) ** 3 - b**3) / (3 * z)
        elif b + z <= 0:
            e1, e2 = sp.S.Zero, sp.S.Zero
        else:
            e1 = q * (b + z) ** 2 / (2 * z)
            e2 = q * (b + z) ** 3 / (3 * z)
    else:
        if b + z >= 0:
            e1 = S * b + q * (z / 2 + b)
            e2 = S * b**2 + q * ((b + z) ** 3 - b**3) / (3 * z)
        elif b <= 0:
            e1, e2 = sp.S.Zero, sp.S.Zero
        else:
            e1 = S * b + q * b**2 / (2 * (-z))
            e2 = S * b**2 + q * b**3 / (3 * (-z))
    return sp.cancel(v + e2 - 2 * mu * e1 + mu**2)


def scalar_loss_00(S, b):
    """Exact limit F_S(0, 0, b) = q/3 - q*(b)_+ + (b)_+^2."""
    S, b = map(sp.sympify, (S, b))
    bp = b if b > 0 else sp.S.Zero
    return sp.cancel((1 - S) / 3 - (1 - S) * bp + bp**2)


def exact_loss(S, a, z, b):
    S, a, z, b = map(sp.sympify, (S, a, z, b))
    if a <= 0 or z == 0:
        raise ValueError("Use the explicit scalar/axis formulas when a=0 or z=0.")
    code = "".join("+" if v >= 0 else "-" for v in (b, a + b, z + b, a + z + b))
    return chamber_loss(S, a, z, b, code)


def exact_loss_all_regimes(S, a, z, b):
    """Evaluate F_S(a, z, b) exactly for all a >= 0 and real z, b (requires concrete real comparable values)."""
    S, a, z, b = map(sp.sympify, (S, a, z, b))
    if a < 0:
        raise ValueError("Require a >= 0.")
    if a == 0 and z == 0:
        return scalar_loss_00(S, b)
    if a == 0:
        return scalar_loss_a0(S, z, b)
    if z == 0:
        return scalar_loss_z0(S, a, b)
    return exact_loss(S, a, z, b)
