"""Exact local certificate rules, independent of the numerical search.

These rules never certify global optimality or completeness of a component list.
Polynomial inputs are SymPy Poly objects over QQ, not evaluated input strings.
"""
from dataclasses import dataclass
import sympy as sp


def qqpoly(p, gens):
    if not isinstance(p, sp.Poly) or p.gens != tuple(gens) or p.domain != sp.QQ:
        raise ValueError('Expected a polynomial over QQ in the specified variables')
    return p


def rational(q):
    if not isinstance(q, (int, sp.Integer, sp.Rational)) or isinstance(q, bool):
        raise ValueError('Expected an exact rational number')
    return sp.Rational(q)


@dataclass(frozen=True)
class IsolatedRoot:
    polynomial: sp.Poly
    lo: sp.Rational
    hi: sp.Rational

    def checked(self):
        p = qqpoly(self.polynomial, self.polynomial.gens)
        if len(p.gens) != 1 or p.degree() < 1:
            raise ValueError('Expected a nonconstant univariate polynomial')
        lo, hi = rational(self.lo), rational(self.hi)
        if not lo < hi or p.eval(lo) == 0 or p.eval(hi) == 0:
            raise ValueError('Use a nonempty interval with nonroot endpoints')
        p = p.sqf_part()
        if p.count_roots(lo, hi) != 1:
            raise ValueError('Interval must contain exactly one distinct real root')
        return p, lo, hi


def zero_at_root(root, numerator):
    """Exact vanishing at the selected root, including repeated-root inputs."""
    p, lo, hi = root.checked()
    n = qqpoly(numerator, p.gens)
    g = sp.gcd(p, n)
    return bool(g.degree() > 0 and g.count_roots(lo, hi) == 1)


def rational_value_equal(root, n1, d1, n2, d2):
    """Compare values at ONE selected algebraic root; denominators must be nonzero."""
    p, _, _ = root.checked()
    for value in (n1, d1, n2, d2):
        qqpoly(value, p.gens)
    if zero_at_root(root, d1) or zero_at_root(root, d2):
        raise ValueError('Rational function denominator vanishes at the selected root')
    return zero_at_root(root, n1*d2 - n2*d1)


def selected_roots_equal(left, right):
    """Equality needs a common root in the intersection, not equal minimal polynomials."""
    p, lo, hi = left.checked()
    q, a, b = right.checked()
    q = sp.Poly(q.as_expr().subs(q.gen, p.gen), p.gen, domain=sp.QQ)
    lo, hi = max(lo, a), min(hi, b)
    if lo >= hi:
        return False
    g = sp.gcd(p, q)
    return bool(g.degree() > 0 and g.count_roots(lo, hi) == 1)


def check_component_identity(generators, numerator, denominator, value,
                             identity_multipliers, inverse, inverse_multipliers,
                             witness):
    """Certify a constant rational value on a nonempty real algebraic set.

    Verify N-value*D=sum(u_i*g_i), inverse*D-1=sum(v_i*g_i),
    and a rational real witness g_i(w)=0. The second identity proves D never
    vanishes on that set. This does NOT prove dimension, feasibility in a
    MAIS activation chamber, stationarity, maximality, or exhaustive coverage.
    """
    if not generators:
        raise ValueError('Expected a nonempty list of defining equations')
    gens = generators[0].gens
    for p in (*generators, numerator, denominator, inverse,
              *identity_multipliers, *inverse_multipliers):
        qqpoly(p, gens)
    if len(generators) != len(identity_multipliers) or len(generators) != len(inverse_multipliers):
        raise ValueError('Each defining equation needs both multipliers')
    value = rational(value)
    if len(witness) != len(gens):
        raise ValueError('Wrong witness dimension')
    point = dict(zip(gens, map(rational, witness)))
    if any(g.as_expr().subs(point) != 0 for g in generators):
        raise ValueError('Witness does not lie on the real algebraic set')
    zero = sp.Poly(0, *gens, domain=sp.QQ)
    identity = sum((u*g for u, g in zip(identity_multipliers, generators)), zero)
    inverse_identity = sum((u*g for u, g in zip(inverse_multipliers, generators)), zero)
    if numerator-value*denominator != identity:
        raise ValueError('Constant-value identity fails')
    if inverse*denominator-sp.Poly(1, *gens, domain=sp.QQ) != inverse_identity:
        raise ValueError('Denominator nonvanishing identity fails')
    return {'constant_value_verified': True, 'real_nonempty_verified': True,
            'global_optimality_verified': False, 'exhaustiveness_verified': False}
