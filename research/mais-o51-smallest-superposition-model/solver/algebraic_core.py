"""Exact rational and algebraic parameter handling, Arb enclosure, and algebraic value comparison.

Never accepts raw floating-point inputs. Provides certified Arb enclosures at
arbitrary precision and exact algebraic equality/order comparison for Phase 2.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any
import flint
from flint import arb
import sympy as sp


class UnresolvedAlgebraicComparison(RuntimeError):
    """Raised when an algebraic sign or equality test cannot be certified."""


def parse_exact_param(val: Any) -> sp.Expr:
    """Parse an exact rational or algebraic parameter value; reject floats."""
    if isinstance(val, float) or isinstance(val, complex):
        raise TypeError(f"Floating-point inputs are forbidden for exact certification: {val!r}")
    if isinstance(val, sp.Float):
        raise TypeError(f"SymPy Float inputs are forbidden for exact certification: {val!r}")
    if isinstance(val, int):
        return sp.Integer(val)
    if isinstance(val, Fraction):
        return sp.Rational(val.numerator, val.denominator)
    if isinstance(val, sp.Basic):
        if val.has(sp.Float):
            raise TypeError(f"Expression contains inexact Float atoms: {val!r}")
        expr = sp.sympify(val)
    elif isinstance(val, str):
        expr = sp.sympify(
            val,
            locals={
                "CRootOf": sp.CRootOf,
                "RootOf": sp.RootOf,
                "sqrt": sp.sqrt,
                "Rational": sp.Rational,
                "Integer": sp.Integer,
            },
        )
        if expr.has(sp.Float):
            raise TypeError(f"String expression produced inexact Float atoms: {val!r}")
    else:
        raise TypeError(f"Unsupported parameter type {type(val)!r}: {val!r}")

    if expr.free_symbols:
        raise ValueError(f"Parameter must be constant (no free symbols): {expr}")
    if not (expr.is_real or expr.is_algebraic):
        # Verify realness via algebraic root check if indeterminate
        try:
            nf = sp.to_number_field(expr)
            if nf.as_expr().is_real is False:
                raise ValueError(f"Non-real algebraic parameter: {expr}")
        except Exception as exc:
            raise ValueError(f"Parameter is not a verified real algebraic number: {expr}") from exc
    return expr


def rat_to_arb(r: sp.Rational, dps: int | None = None) -> arb:
    """Convert an exact SymPy Rational/Integer to a certified FLINT arb ball."""
    if dps is not None:
        flint.ctx.dps = max(flint.ctx.dps, dps)
    r = sp.Rational(r)
    return arb(int(r.p)) / arb(int(r.q))


def rat_interval_to_arb(lo: sp.Rational, hi: sp.Rational, dps: int | None = None) -> arb:
    """Convert an exact rational interval [lo, hi] to a certified FLINT arb ball."""
    if dps is not None:
        flint.ctx.dps = max(flint.ctx.dps, dps)
    return rat_to_arb(lo).union(rat_to_arb(hi))


def arb_to_rat_bounds(x: arb) -> tuple[sp.Rational, sp.Rational]:
    """Convert any finite FLINT arb ball to exact rational bounds [lo_r, hi_r] without precision loss."""
    lo = x.lower()
    hi = x.upper()

    def _exact_arb_to_rat(pt: arb) -> sp.Rational:
        if pt == 0:
            return sp.S.Zero
        m, e = pt.man_exp()
        m_i, e_i = int(m), int(e)
        if e_i >= 0:
            return sp.Rational(m_i * (1 << e_i), 1)
        return sp.Rational(m_i, 1 << (-e_i))

    return _exact_arb_to_rat(lo), _exact_arb_to_rat(hi)


def refine_croot_interval(rt: sp.CRootOf, eps: sp.Rational) -> tuple[sp.Rational, sp.Rational]:
    """Refine a SymPy CRootOf isolating interval to width <= eps using exact polynomial refinement."""
    poly = sp.Poly(rt.poly.as_expr(), rt.poly.gen, domain=sp.QQ)
    iv = rt._get_interval()
    lo, hi = sp.Rational(iv.a), sp.Rational(iv.b)
    if lo == hi:
        return lo, hi
    if hi - lo > eps:
        lo, hi = sp.polys.polytools.refine_root(poly, lo, hi, eps=eps)
        lo, hi = sp.Rational(lo), sp.Rational(hi)
    return lo, hi


def _arb_pow_int(x: arb, e: int) -> arb:
    """Integer power via binary exponentiation, avoiding Arb midpoint-zero ball NaNs."""
    if e == 0:
        return arb(1)
    if e < 0:
        if x.contains(0):
            raise ZeroDivisionError("Interval denominator contains 0")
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


def _eval_tree_arb(expr: sp.Expr, dps: int) -> arb:
    """Certified recursive evaluation of an exact real algebraic expression tree in Arb."""
    flint.ctx.dps = max(flint.ctx.dps, dps)
    if isinstance(expr, (sp.Integer, sp.Rational, int)):
        return rat_to_arb(sp.Rational(expr))
    if isinstance(expr, sp.AlgebraicNumber):
        return _eval_tree_arb(expr.as_expr(), dps)
    if isinstance(expr, sp.CRootOf):
        if not expr.is_real:
            raise ValueError(f"Non-real CRootOf encountered: {expr}")
        eps = sp.Rational(1, 10 ** (dps + 6))
        lo, hi = refine_croot_interval(expr, eps)
        return rat_interval_to_arb(lo, hi)
    if isinstance(expr, sp.Add):
        acc = arb(0)
        for arg in expr.args:
            acc = acc + _eval_tree_arb(arg, dps)
        return acc
    if isinstance(expr, sp.Mul):
        acc = arb(1)
        for arg in expr.args:
            acc = acc * _eval_tree_arb(arg, dps)
        return acc
    if isinstance(expr, sp.Pow):
        base, exp = expr.args
        b_iv = _eval_tree_arb(base, dps)
        if isinstance(exp, sp.Integer):
            e_int = int(exp)
            if e_int < 0 and b_iv.contains(0):
                raise ZeroDivisionError("Interval denominator contains 0")
            return _arb_pow_int(b_iv, e_int)
        if isinstance(exp, sp.Rational):
            p_i, q_i = int(exp.p), int(exp.q)
            if q_i == 2:
                if b_iv.lower() < 0:
                    raise ValueError(f"Radicand interval crosses <= 0 for sqrt: {b_iv}")
                val = b_iv.sqrt()
                if p_i < 0 and val.contains(0):
                    raise ZeroDivisionError("Interval denominator contains 0")
                return _arb_pow_int(val, p_i)
            if p_i < 0 and b_iv.contains(0):
                raise ZeroDivisionError("Interval denominator contains 0")
            if b_iv.lower() > 0:
                return (b_iv.log() * (arb(p_i) / arb(q_i))).exp()
            if q_i % 2 == 1 and b_iv.upper() < 0:
                neg_root = ((-b_iv).log() * (arb(p_i) / arb(q_i))).exp()
                return -neg_root if p_i % 2 != 0 else neg_root
            raise ValueError(f"Unsupported fractional power interval: {expr} on {b_iv}")
        raise ValueError(f"Non-rational exponent not supported: {expr}")
    if expr.func is sp.Abs:
        return abs(_eval_tree_arb(expr.args[0], dps))
    if expr.func is sp.Max:
        vals = [_eval_tree_arb(a, dps) for a in expr.args]
        lo = vals[0].lower()
        hi = vals[0].upper()
        for v in vals[1:]:
            if v.lower() > lo:
                lo = v.lower()
            if v.upper() > hi:
                hi = v.upper()
        return arb(lo).union(arb(hi))
    if expr.func is sp.Min:
        vals = [_eval_tree_arb(a, dps) for a in expr.args]
        lo = vals[0].lower()
        hi = vals[0].upper()
        for v in vals[1:]:
            if v.lower() < lo:
                lo = v.lower()
            if v.upper() < hi:
                hi = v.upper()
        return arb(lo).union(arb(hi))
    raise TypeError(f"Unsupported expression node for certified Arb evaluation: {type(expr)} {expr}")


def expr_to_arb(expr: sp.Expr, dps: int = 60) -> arb:
    """Convert any exact rational/algebraic SymPy expression to a certified Arb ball."""
    expr = sp.sympify(expr)
    for work_dps in (dps, max(dps + 40, 120), max(dps + 120, 260)):
        try:
            iv = _eval_tree_arb(expr, work_dps)
            # Round down working precision only outward if requested, or keep >= dps
            return iv
        except (ZeroDivisionError, ValueError):
            # Try exact minimal polynomial isolation if cancellation occurred
            pass
    # Fallback: minimal polynomial real-root isolation
    x = sp.Dummy("alg_x")
    mpoly = sp.Poly(sp.minimal_polynomial(expr, x), x, domain=sp.QQ)
    # Use high-precision evalf only to pick which isolating interval, then verify via exact sign if needed
    ivs = sp.polys.polytools.intervals(mpoly, eps=sp.Rational(1, 10 ** (dps + 8)))
    for iv, _ in ivs:
        lo, hi = sp.Rational(iv[0]), sp.Rational(iv[1])
        if exact_sign(expr - lo) >= 0 and exact_sign(hi - expr) >= 0:
            return rat_interval_to_arb(lo, hi, dps=dps)
    raise UnresolvedAlgebraicComparison(f"Could not enclose algebraic expression in Arb: {expr}")


def exact_sign(expr: sp.Expr) -> int:
    """Exact certified sign (-1, 0, +1) of a constant rational/algebraic expression."""
    expr = sp.cancel(sp.sympify(expr))
    if expr == 0:
        return 0
    if expr.is_Rational:
        return 1 if expr > 0 else -1
    # Fast certified Arb filter at increasing precision
    for dps in (60, 160):
        try:
            iv = _eval_tree_arb(expr, dps)
            if iv > arb(0):
                return 1
            if iv < arb(0):
                return -1
        except (ZeroDivisionError, ValueError):
            pass
    # Exact algebraic number field root sign check
    try:
        nf = sp.to_number_field(expr)
        rt = nf.to_root()
        if rt == 0:
            return 0
        if rt.is_positive is True:
            return 1
        if rt.is_negative is True:
            return -1
    except Exception:
        pass
    # Minimal polynomial zero check
    x = sp.Dummy("sgn_x")
    mpoly = sp.Poly(sp.minimal_polynomial(expr, x), x, domain=sp.QQ)
    if mpoly.eval(0) == 0 and mpoly.degree() == 1:
        return 0
    # Use exact rational intervals of minimal_polynomial and tree arb to disambiguate
    for dps in (300, 600):
        try:
            iv = _eval_tree_arb(expr, dps)
            if iv > arb(0):
                return 1
            if iv < arb(0):
                return -1
        except (ZeroDivisionError, ValueError):
            pass
    raise UnresolvedAlgebraicComparison(f"Cannot certify exact sign of {expr}")


@dataclass
class ExactAlgebraicEnv:
    """Normalized algebraic parameter environment Q or Q(theta) for (S, I, lam)."""

    S: sp.Expr
    I: sp.Expr
    lam: sp.Expr
    is_rational: bool
    theta_sym: sp.Symbol
    theta_expr: sp.Expr
    theta_minpoly: sp.Poly | None
    field: Any
    S_rep: sp.Expr
    I_rep: sp.Expr
    lam_rep: sp.Expr

    @classmethod
    def from_inputs(cls, S_in: Any, I_in: Any, lam_in: Any) -> "ExactAlgebraicEnv":
        S = parse_exact_param(S_in)
        I = parse_exact_param(I_in)
        lam = parse_exact_param(lam_in)
        if not (exact_sign(S) > 0 and exact_sign(1 - S) > 0 and exact_sign(I) > 0 and exact_sign(lam) > 0):
            raise ValueError("Admissible parameters require 0 < S < 1, I > 0, lam > 0")
        theta_sym = sp.Symbol("_theta_alg", real=True)
        if all(e.is_Rational for e in (S, I, lam)):
            return cls(
                S=S,
                I=I,
                lam=lam,
                is_rational=True,
                theta_sym=theta_sym,
                theta_expr=sp.S.One,
                theta_minpoly=None,
                field=sp.QQ,
                S_rep=S,
                I_rep=I,
                lam_rep=lam,
            )
        alg_atoms = {a for e in (S, I, lam) for a in e.atoms(sp.CRootOf, sp.AlgebraicNumber)}
        has_frac_pow = any(
            not p.exp.is_Integer
            for e in (S, I, lam)
            for p in e.atoms(sp.Pow)
            if p.base.free_symbols == set()
        )
        nf = None
        if len(alg_atoms) == 1 and not has_frac_pow:
            r0 = next(iter(alg_atoms))
            try:
                nf_try = sp.to_number_field(r0)
                K_try = sp.QQ.algebraic_field(nf_try)
                for e in (S, I, lam):
                    K_try.from_sympy(e)
                nf, K = nf_try, K_try
            except Exception:
                nf = None
        if nf is None:
            nf = sp.to_number_field([S, I, lam])
            K = sp.QQ.algebraic_field(nf)
        mpoly = sp.Poly(nf.minpoly.as_expr().subs(nf.minpoly.gen, theta_sym), theta_sym, domain=sp.QQ)

        def _to_rep(val: sp.Expr) -> sp.Expr:
            anp = K.from_sympy(val)
            return sp.Poly.from_list(anp.rep, theta_sym).as_expr()

        return cls(
            S=S,
            I=I,
            lam=lam,
            is_rational=False,
            theta_sym=theta_sym,
            theta_expr=nf.as_expr(),
            theta_minpoly=mpoly,
            field=K,
            S_rep=_to_rep(S),
            I_rep=_to_rep(I),
            lam_rep=_to_rep(lam),
        )

    def to_arb(self, expr: sp.Expr, dps: int = 60) -> arb:
        return expr_to_arb(expr, dps=dps)

    def params_arb(self, dps: int = 60) -> tuple[arb, arb, arb]:
        return self.to_arb(self.S, dps), self.to_arb(self.I, dps), self.to_arb(self.lam, dps)

    def exact_sign(self, expr: sp.Expr) -> int:
        if not self.is_rational:
            try:
                if hasattr(expr, "is_zero") and self.field.from_sympy(expr).is_zero:
                    return 0
            except Exception:
                pass
        return exact_sign(expr)

    def express_in_field(self, expr: sp.Expr) -> sp.Expr:
        """Express a polynomial/rational expression in S, I, lam as an element of Q(theta)."""
        if self.is_rational:
            return sp.Rational(expr)
        anp = self.field.from_sympy(expr)
        return sp.Poly.from_list(anp.rep, self.theta_sym).as_expr()

    def theta_interval(self, eps: sp.Rational = sp.Rational(1, 10**40)) -> tuple[sp.Rational, sp.Rational]:
        if self.is_rational:
            return sp.S.One, sp.S.One
        assert self.theta_minpoly is not None
        ivs = sp.polys.polytools.intervals(self.theta_minpoly, eps=eps)
        # Disambiguate using high-precision Arb ball of theta_expr
        for iv, _ in ivs:
            lo, hi = sp.Rational(iv[0]), sp.Rational(iv[1])
            if exact_sign(self.theta_expr - lo) >= 0 and exact_sign(hi - self.theta_expr) >= 0:
                return lo, hi
        raise UnresolvedAlgebraicComparison("Failed to isolate primitive element theta")


@dataclass
class AlgebraicValueSpec:
    """Exact representation of an algebraic objective value for certified comparison.

    kind == 'expr': exact SymPy expression in S, I, lam (e.g. axis I*v)
    kind == 'univariate': rational function val_expr(var) at a real root of poly(var) in box=(lo, hi)
    kind == 'arb_only': fallback enclosure (used only when exact univariate polynomial exceeds budget)
    """

    kind: str
    expr: sp.Expr | None = None
    poly: sp.Poly | None = None
    var: sp.Symbol | None = None
    box: tuple[sp.Rational, sp.Rational] | None = None
    val_expr: sp.Expr | None = None
    arb_fn: Any = None  # callable(dps) -> arb
    minpoly_fn: Any = None  # optional lazy callable(y_sym) -> sp.Poly | None over QQ

    def to_arb(self, env: ExactAlgebraicEnv, dps: int = 60) -> arb:
        flint.ctx.dps = max(flint.ctx.dps, dps)
        if self.kind == "expr":
            assert self.expr is not None
            return env.to_arb(self.expr, dps=dps)
        if self.kind == "univariate":
            assert self.poly is not None and self.var is not None and self.box is not None and self.val_expr is not None
            lo, hi = self.box
            eps = sp.Rational(1, 10 ** (dps + 6))
            if self.poly.domain == sp.QQ:
                if hi - lo > eps:
                    lo, hi = sp.polys.polytools.refine_root(self.poly, lo, hi, eps=eps)
                    lo, hi = sp.Rational(lo), sp.Rational(hi)
                    self.box = (lo, hi)
                x_iv = rat_interval_to_arb(lo, hi, dps=dps)
                return _eval_rational_in_var_arb(self.val_expr, self.var, x_iv, env, dps)
            # Polynomial over Q(theta): refine by bisection using Arb sign at midpoint
            x_iv = rat_interval_to_arb(lo, hi, dps=dps)
            return _eval_rational_in_var_arb(self.val_expr, self.var, x_iv, env, dps)
        if self.kind == "arb_only" and self.arb_fn is not None:
            return self.arb_fn(dps)
        raise UnresolvedAlgebraicComparison("Invalid AlgebraicValueSpec")

    def minimal_poly_QQ(self, env: ExactAlgebraicEnv, y_sym: sp.Symbol) -> sp.Poly | None:
        """Return squarefree polynomial in Q[y_sym] satisfied by this value, if available."""
        if self.kind == "expr":
            assert self.expr is not None
            try:
                mp = sp.minimal_polynomial(self.expr, y_sym)
                return sp.Poly(mp, y_sym, domain=sp.QQ)
            except Exception:
                return None
        if self.kind == "univariate":
            assert self.poly is not None and self.var is not None and self.val_expr is not None
            num, den = sp.fraction(sp.cancel(self.val_expr))
            rel = sp.expand(y_sym * den - num)
            if env.is_rational:
                p_expr = self.poly.as_expr()
                res = sp.resultant(sp.Poly(p_expr, self.var, domain=sp.QQ), sp.Poly(rel, self.var, y_sym, domain=sp.QQ), self.var)
                poly_y = sp.Poly(res, y_sym, domain=sp.QQ)
                return sp.Poly(sp.sqf_part(poly_y.as_expr(), y_sym), y_sym, domain=sp.QQ)
            # Over Q(theta): eliminate var and theta!
            assert env.theta_minpoly is not None
            t_sym = env.theta_sym
            p_expr = self.poly.as_expr()
            r1 = sp.resultant(p_expr, rel, self.var)
            r2 = sp.resultant(env.theta_minpoly.as_expr(), r1, t_sym)
            poly_y = sp.Poly(r2, y_sym, domain=sp.QQ)
            return sp.Poly(sp.sqf_part(poly_y.as_expr(), y_sym), y_sym, domain=sp.QQ)
        if self.minpoly_fn is not None:
            return self.minpoly_fn(y_sym)
        return None


def _eval_rational_in_var_arb(expr: sp.Expr, var: sp.Symbol, x_iv: arb, env: ExactAlgebraicEnv, dps: int) -> arb:
    """Evaluate a rational expression in (var, S, I, lam) over Arb intervals."""
    flint.ctx.dps = max(flint.ctx.dps, dps)
    num, den = sp.fraction(sp.cancel(expr))
    S_iv, I_iv, lam_iv = env.params_arb(dps)
    sub_map = {var: x_iv, sp.Symbol("S"): S_iv, sp.Symbol("I"): I_iv, sp.Symbol("lam"): lam_iv, env.theta_sym: env.to_arb(env.theta_expr, dps)}

    def _ev(node: sp.Expr) -> arb:
        if node in sub_map:
            return sub_map[node]
        if isinstance(node, (sp.Integer, sp.Rational, int)):
            return rat_to_arb(sp.Rational(node), dps)
        if isinstance(node, sp.Add):
            acc = arb(0)
            for a in node.args:
                acc += _ev(a)
            return acc
        if isinstance(node, sp.Mul):
            acc = arb(1)
            for a in node.args:
                acc *= _ev(a)
            return acc
        if isinstance(node, sp.Pow):
            b_v = _ev(node.args[0])
            e_v = int(node.args[1])
            return _arb_pow_int(b_v, e_v)
        return env.to_arb(node, dps)

    d_iv = _ev(den)
    if d_iv.contains(0):
        raise ZeroDivisionError("Denominator interval contains 0 during algebraic value evaluation")
    return _ev(num) / d_iv


def compare_algebraic_values(env: ExactAlgebraicEnv, val_a: AlgebraicValueSpec, val_b: AlgebraicValueSpec) -> tuple[int, str]:
    """Rigorously compare two algebraic values: returns (-1, 0, +1) and proof mode.

    Raises UnresolvedAlgebraicComparison if neither interval refinement nor exact
    algebraic elimination can separate or certify equality.
    """
    # Fast path for two pure expressions
    if val_a.kind == "expr" and val_b.kind == "expr":
        assert val_a.expr is not None and val_b.expr is not None
        s = env.exact_sign(val_a.expr - val_b.expr)
        return s, "EXACT_EXPR_SIGN"

    # Stage 1: Adaptive Arb precision refinement
    for dps in (60, 140, 260):
        try:
            ia = val_a.to_arb(env, dps=dps)
            ib = val_b.to_arb(env, dps=dps)
            if ia < ib:
                return -1, f"CERTIFIED_ARB_{dps}_DPS"
            if ia > ib:
                return 1, f"CERTIFIED_ARB_{dps}_DPS"
        except (ZeroDivisionError, ValueError):
            pass

    # Stage 2: Exact minimal polynomial equality/separation test
    y = sp.Dummy("cmp_y")
    z = sp.Dummy("cmp_z")
    pa = val_a.minimal_poly_QQ(env, y)
    pb = val_b.minimal_poly_QQ(env, y)
    if pa is not None and pb is not None:
        # D(z) has val_a - val_b among its roots: res_y(pa(y), pb(y - z))
        pb_shifted = sp.Poly(pb.as_expr().subs(y, y - z), y, z, domain=sp.QQ)
        diff_res = sp.resultant(sp.Poly(pa.as_expr(), y, z, domain=sp.QQ), pb_shifted, y)
        dz = sp.Poly(sp.sqf_part(diff_res, z), z, domain=sp.QQ)
        if dz.eval(0) != 0:
            # Strictly unequal! Refine Arb until separated
            for dps in (400, 800, 1600):
                try:
                    ia = val_a.to_arb(env, dps=dps)
                    ib = val_b.to_arb(env, dps=dps)
                    if ia < ib:
                        return -1, f"SEPARATED_ALGEBRAIC_ARB_{dps}"
                    if ia > ib:
                        return 1, f"SEPARATED_ALGEBRAIC_ARB_{dps}"
                except (ZeroDivisionError, ValueError):
                    pass
            raise UnresolvedAlgebraicComparison("Values proven unequal via D(0)!=0 but precision limit exceeded")
        # D(0) == 0: check if 0 is the UNIQUE root of D(z) inside ia - ib!
        for dps in (140, 300, 600):
            try:
                ia = val_a.to_arb(env, dps=dps)
                ib = val_b.to_arb(env, dps=dps)
                diff_iv = ia - ib
                if diff_iv < arb(0):
                    return -1, f"CERTIFIED_ARB_{dps}_DPS"
                if diff_iv > arb(0):
                    return 1, f"CERTIFIED_ARB_{dps}_DPS"
                lo_r, hi_r = arb_to_rat_bounds(diff_iv)
                if dz.count_roots(lo_r, hi_r) == 1 and dz.eval(0) == 0 and lo_r <= 0 <= hi_r:
                    return 0, "EXACT_ALGEBRAIC_EQUALITY_UNIQUE_ZERO"
            except (ZeroDivisionError, ValueError):
                pass

    raise UnresolvedAlgebraicComparison("Could not separate or equate overlapping algebraic values")
