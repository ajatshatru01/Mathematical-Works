"""Exact FLINT/SymPy multivariate elimination, degeneracy handling, and algebraic root certification."""
from __future__ import annotations

from pathlib import Path
import sys
import flint
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
sys.path.insert(0, str(ROOT / "solver"))

from chamber_kernels import CHAMBER_F, CHAMBER_GRAD, POSITIVE_CODES, NEGATIVE_CODES
from algebraic_core import (
    ExactAlgebraicEnv,
    AlgebraicValueSpec,
    arb_to_rat_bounds,
    rat_interval_to_arb,
    rat_to_arb,
    exact_sign,
)


def _to_flint_mpoly(expr: sp.Expr, ctx: flint.fmpz_mpoly_ctx, syms: tuple[sp.Symbol, ...]) -> flint.fmpz_mpoly:
    expr = sp.expand(expr)
    if expr == 0:
        return ctx.from_dict({})
    poly = sp.Poly(expr, *syms)
    terms = poly.terms()
    den = sp.ilcm(*[sp.fraction(sp.Rational(c))[1] for _, c in terms])
    d = {m: int(sp.Rational(c) * den) for m, c in terms}
    f = ctx.from_dict(d)
    _, pf = f.primitive()
    return pf


def _flint_to_sympy(poly: flint.fmpz_mpoly, syms: tuple[sp.Symbol, ...]) -> sp.Expr:
    if poly.is_zero():
        return sp.S.Zero
    terms = []
    for mon, coef in zip(poly.monoms(), poly.coeffs()):
        term = sp.Integer(int(coef))
        for sym, exp in zip(syms, mon):
            if exp:
                term *= sym**int(exp)
        terms.append(term)
    return sp.Add(*terms)


def _strip_monomial_vars(f: flint.fmpz_mpoly, ctx: flint.fmpz_mpoly_ctx, strip_indices: tuple[int, ...]) -> flint.fmpz_mpoly:
    """Divide out monomial powers of strictly positive variables (like a, t)."""
    if f.is_zero():
        return f
    monoms = f.monoms()
    coeffs = f.coeffs()
    mins = [min(m[idx] for m in monoms) for idx in strip_indices]
    if all(v == 0 for v in mins):
        _, pf = f.primitive()
        return pf
    d = {}
    for m, c in zip(monoms, coeffs):
        ml = list(m)
        for idx, mn in zip(strip_indices, mins):
            ml[idx] -= mn
        d[tuple(ml)] = int(c)
    out = ctx.from_dict(d)
    _, pf = out.primitive()
    return pf


def _eval_mpoly_at_arb(
    poly: flint.fmpz_mpoly,
    a_iv: flint.arb,
    t_iv: flint.arb,
    theta_iv: flint.arb | None = None,
) -> flint.arb:
    """Evaluate a polynomial in (b1, b2, a, t[, theta]) with deg(b1)=deg(b2)=0 on Arb intervals."""
    tot = flint.arb(0)
    has_theta = len(poly.degrees()) == 5
    for mon, coef in zip(poly.monoms(), poly.coeffs()):
        term = flint.arb(int(coef))
        if mon[2]:
            term *= a_iv ** int(mon[2])
        if mon[3]:
            term *= t_iv ** int(mon[3])
        if has_theta and mon[4]:
            assert theta_iv is not None
            term *= theta_iv ** int(mon[4])
        tot += term
    return tot


def _eval_sympy_poly_at_arb(expr: sp.Expr, subs_arb: dict[sp.Symbol, flint.arb]) -> flint.arb:
    expr = sp.expand(expr)
    if expr == 0:
        return flint.arb(0)
    syms = tuple(subs_arb.keys())
    poly = sp.Poly(expr, *syms)
    tot = flint.arb(0)
    for mon, coef in poly.terms():
        cr = sp.Rational(coef)
        term = flint.arb(int(cr.p)) / flint.arb(int(cr.q))
        for sym, exp in zip(syms, mon):
            if exp:
                term *= subs_arb[sym] ** int(exp)
        tot += term
    return tot


def symmetric_exact_candidates(
    S_val,
    I_val,
    lam_val,
    eps: sp.Rational = sp.Rational(1, 10**35),
    env: ExactAlgebraicEnv | None = None,
) -> list[dict]:
    """Enumerate all feasible symmetric (w2 = -w1, b1 = b2) stationary roots at I=1.

    Supports both rational and algebraic (S, I, lam) inputs, repeated roots,
    non-linear bias fibers, and activation-boundary solutions.
    """
    if env is None:
        env = ExactAlgebraicEnv.from_inputs(S_val, I_val, lam_val)
    if env.exact_sign(env.I - 1) != 0:
        raise ValueError("Symmetric w2=-w1 manifold only applies to I=1")

    r, b = sp.symbols("r b", real=True)
    S_rep = env.S_rep
    lam_rep = env.lam_rep
    out = []

    for code in ("-+--", "++-+", "++++"):
        L = 2 * CHAMBER_F[code](S_rep, r, -r, b) + 2 * lam_rep * r**2
        p = sp.fraction(sp.cancel(sp.diff(L, b)))[0]
        h = sp.fraction(sp.cancel(sp.diff(L, r)))[0]

        if env.is_rational:
            res = sp.resultant(p, h, b)
            factors = [f for f, _ in sp.factor_list(res, r)[1] if f != r and sp.degree(f, r) > 0]
            for factor in factors:
                G = sp.groebner([p, h, factor], b, r, domain=sp.QQ)
                if list(G) == [1]:
                    continue
                linear = next((g for g in G if sp.degree(g, b) == 1), None)
                if linear is not None:
                    B = sp.cancel(-linear.subs(b, 0) / sp.diff(linear, b))
                    for eq in (p, h):
                        num, den = sp.fraction(sp.cancel(eq.subs(b, B)))
                        if sp.rem(num, factor, r) != 0 or sp.gcd(den, factor) != 1:
                            raise AssertionError("Algebraic reduction verification failed")
                    val_expr = sp.cancel(L.subs(b, B))
                    factor_poly = sp.Poly(factor, r, domain=sp.QQ)
                    for box, _ in sp.polys.polytools.intervals(factor_poly, eps=eps):
                        if box[1] <= 0:
                            continue
                        cur_box = (sp.Rational(box[0]), sp.Rational(box[1]))
                        if cur_box[0] <= 0:
                            cur_box = sp.polys.polytools.refine_root(factor_poly, cur_box[0], cur_box[1], eps=cur_box[1] / 100)
                            cur_box = (sp.Rational(cur_box[0]), sp.Rational(cur_box[1]))
                        # Feasibility check with adaptive refinement
                        while True:
                            flint.ctx.dps = 80
                            r_iv = rat_interval_to_arb(cur_box[0], cur_box[1], dps=80)
                            signed = (B, r + B, -r + B, B)
                            feasible = True
                            signs = []
                            undecided = False
                            for expr, sym in zip(signed, code):
                                nn, _ = sp.fraction(sp.cancel(expr))
                                if sp.rem(nn, factor, r) == 0:
                                    signs.append("0")
                                    continue
                                val_iv = _eval_sympy_poly_at_arb(nn, {r: r_iv})
                                if val_iv > flint.arb(0):
                                    act = "+"
                                elif val_iv < flint.arb(0):
                                    act = "-"
                                else:
                                    undecided = True
                                    break
                                signs.append(act)
                                if sym != act:
                                    feasible = False
                            if not undecided:
                                break
                            cur_box = sp.polys.polytools.refine_root(factor_poly, cur_box[0], cur_box[1], eps=(cur_box[1] - cur_box[0]) / 100)
                            cur_box = (sp.Rational(cur_box[0]), sp.Rational(cur_box[1]))

                        b_iv = _eval_sympy_poly_at_arb(sp.fraction(sp.cancel(B))[0], {r: r_iv}) / _eval_sympy_poly_at_arb(sp.fraction(sp.cancel(B))[1], {r: r_iv})
                        l_iv = _eval_sympy_poly_at_arb(sp.fraction(sp.cancel(val_expr))[0], {r: r_iv}) / _eval_sympy_poly_at_arb(sp.fraction(sp.cancel(val_expr))[1], {r: r_iv})
                        out.append({
                            "status": "EXACT_ALGEBRAIC_ROOT",
                            "chamber_pair": (code, code),
                            "sign": -1,
                            "symmetric": True,
                            "polynomial_r": sp.Poly(factor, r).as_expr(),
                            "r_interval": cur_box,
                            "bias_rational_function": B,
                            "bias_interval": arb_to_rat_bounds(b_iv),
                            "corner_signs": signs,
                            "feasible": feasible,
                            "loss_interval": arb_to_rat_bounds(l_iv),
                            "value_spec": AlgebraicValueSpec(
                                kind="univariate",
                                poly=factor_poly,
                                var=r,
                                box=cur_box,
                                val_expr=val_expr,
                            ),
                        })
                else:
                    # Handle non-linear or higher-degree bias fibers explicitly via resultant in b
                    res_b = sp.resultant(p, h, r)
                    # Check if p and h share a common factor (1D curve)
                    g_ph = sp.gcd(sp.Poly(p, b, r, domain=sp.QQ), sp.Poly(h, b, r, domain=sp.QQ))
                    if g_ph.total_degree() > 0:
                        out.append({
                            "status": "POSITIVE_DIMENSIONAL_SYMMETRIC",
                            "chamber_pair": (code, code),
                            "sign": -1,
                            "symmetric": True,
                            "component_poly": str(g_ph.as_expr()),
                        })
                        continue
                    # Solve each isolated r root directly for b roots of p(b, r) == 0
                    factor_poly = sp.Poly(factor, r, domain=sp.QQ)
                    b_factors = [bf for bf, _ in sp.factor_list(res_b, b)[1] if sp.degree(bf, b) > 0]
                    for r_box, _ in sp.polys.polytools.intervals(factor_poly, eps=eps):
                        if r_box[1] <= 0:
                            continue
                        r_iv = rat_interval_to_arb(sp.Rational(r_box[0]), sp.Rational(r_box[1]), dps=80)
                        for bf in b_factors:
                            bf_poly = sp.Poly(bf, b, domain=sp.QQ)
                            for b_box, _ in sp.polys.polytools.intervals(bf_poly, eps=eps):
                                b_iv = rat_interval_to_arb(sp.Rational(b_box[0]), sp.Rational(b_box[1]), dps=80)
                                p_iv = _eval_sympy_poly_at_arb(p, {r: r_iv, b: b_iv})
                                h_iv = _eval_sympy_poly_at_arb(h, {r: r_iv, b: b_iv})
                                if not (p_iv.contains(0) and h_iv.contains(0)):
                                    continue
                                signed = (b, r + b, -r + b, b)
                                feasible = True
                                signs = []
                                for expr, sym in zip(signed, code):
                                    s_iv = _eval_sympy_poly_at_arb(expr, {r: r_iv, b: b_iv})
                                    if s_iv > flint.arb(0):
                                        act = "+"
                                    elif s_iv < flint.arb(0):
                                        act = "-"
                                    else:
                                        act = "0"
                                    signs.append(act)
                                    if act != "0" and sym != act:
                                        feasible = False
                                l_iv = _eval_sympy_poly_at_arb(sp.fraction(sp.cancel(L))[0], {r: r_iv, b: b_iv}) / _eval_sympy_poly_at_arb(sp.fraction(sp.cancel(L))[1], {r: r_iv, b: b_iv})
                                out.append({
                                    "status": "EXACT_ALGEBRAIC_ROOT",
                                    "chamber_pair": (code, code),
                                    "sign": -1,
                                    "symmetric": True,
                                    "polynomial_r": sp.Poly(factor, r).as_expr(),
                                    "r_interval": (sp.Rational(r_box[0]), sp.Rational(r_box[1])),
                                    "bias_rational_function": f"root_of({bf})",
                                    "bias_interval": arb_to_rat_bounds(b_iv),
                                    "corner_signs": signs,
                                    "feasible": feasible,
                                    "loss_interval": arb_to_rat_bounds(l_iv),
                                    "value_spec": AlgebraicValueSpec(
                                        kind="arb_only",
                                        arb_fn=lambda dps, rb=r_box, bb=b_box, fp=factor_poly, bp=bf_poly, L_e=L: _refine_rb_loss(fp, bp, rb, bb, L_e, r, b, env, dps),
                                    ),
                                })
        else:
            # Algebraic parameters in Q(theta)
            th = env.theta_sym
            assert env.theta_minpoly is not None
            mp_th = env.theta_minpoly.as_expr()
            res_b = sp.resultant(p, h, b)
            res_th = sp.resultant(mp_th, res_b, th)
            factors = [f for f, _ in sp.factor_list(res_th, r)[1] if f != r and sp.degree(f, r) > 0]
            th_lo, th_hi = env.theta_interval(eps)
            th_iv = rat_interval_to_arb(th_lo, th_hi, dps=80)
            for factor in factors:
                factor_poly = sp.Poly(factor, r, domain=sp.QQ)
                for box, _ in sp.polys.polytools.intervals(factor_poly, eps=eps):
                    if box[1] <= 0:
                        continue
                    cur_box = (sp.Rational(box[0]), sp.Rational(box[1]))
                    r_iv = rat_interval_to_arb(cur_box[0], cur_box[1], dps=80)
                    if not _eval_sympy_poly_at_arb(res_b, {r: r_iv, th: th_iv}).contains(0):
                        continue
                    # Solve p(b) = 0 at (r_iv, th_iv) via Arb roots / cubic or quadratic
                    p_poly_b = sp.Poly(p, b)
                    b_cands = _isolate_lowdeg_roots_arb(p_poly_b, b, {r: r_iv, th: th_iv})
                    for b_iv in b_cands:
                        h_iv = _eval_sympy_poly_at_arb(h, {r: r_iv, b: b_iv, th: th_iv})
                        if not h_iv.contains(0):
                            continue
                        signed = (b, r + b, -r + b, b)
                        feasible = True
                        signs = []
                        for expr, sym in zip(signed, code):
                            s_iv = _eval_sympy_poly_at_arb(expr, {r: r_iv, b: b_iv, th: th_iv})
                            if s_iv > flint.arb(0):
                                act = "+"
                            elif s_iv < flint.arb(0):
                                act = "-"
                            else:
                                act = "0"
                            signs.append(act)
                            if act != "0" and sym != act:
                                feasible = False
                        l_num, l_den = sp.fraction(sp.cancel(L))
                        l_iv = _eval_sympy_poly_at_arb(l_num, {r: r_iv, b: b_iv, th: th_iv}) / _eval_sympy_poly_at_arb(l_den, {r: r_iv, b: b_iv, th: th_iv})
                        b_ref_bounds = arb_to_rat_bounds(b_iv)
                        out.append({
                            "status": "EXACT_ALGEBRAIC_ROOT",
                            "chamber_pair": (code, code),
                            "sign": -1,
                            "symmetric": True,
                            "polynomial_r": sp.Poly(factor, r).as_expr(),
                            "r_interval": cur_box,
                            "bias_rational_function": f"algebraic_branch({code})",
                            "bias_interval": b_ref_bounds,
                            "corner_signs": signs,
                            "feasible": feasible,
                            "loss_interval": arb_to_rat_bounds(l_iv),
                            "value_spec": AlgebraicValueSpec(
                                kind="arb_only",
                                arb_fn=lambda dps, fp=factor_poly, cb=cur_box, pp=p_poly_b, L_e=L, b_s=b, r_s=r, br=b_ref_bounds: _refine_alg_sym_loss(fp, cb, pp, L_e, b_s, r_s, env, dps, br),
                                minpoly_fn=lambda y_s, fp=factor_poly, cb=cur_box, pp=p_poly_b, L_e=L, b_s=b, r_s=r, br=b_ref_bounds: _alg_sym_minpoly_qq(fp, cb, pp, L_e, b_s, r_s, env, y_s, br),
                            ),
                        })
    return out


def _refine_rb_loss(fp, bp, rb, bb, L_e, r, b, env, dps):
    eps = sp.Rational(1, 10 ** (dps + 6))
    rlo, rhi = sp.polys.polytools.refine_root(fp, sp.Rational(rb[0]), sp.Rational(rb[1]), eps=eps)
    blo, bhi = sp.polys.polytools.refine_root(bp, sp.Rational(bb[0]), sp.Rational(bb[1]), eps=eps)
    flint.ctx.dps = max(flint.ctx.dps, dps)
    r_iv = rat_interval_to_arb(sp.Rational(rlo), sp.Rational(rhi), dps=dps)
    b_iv = rat_interval_to_arb(sp.Rational(blo), sp.Rational(bhi), dps=dps)
    ln, ld = sp.fraction(sp.cancel(L_e))
    return _eval_sympy_poly_at_arb(ln, {r: r_iv, b: b_iv}) / _eval_sympy_poly_at_arb(ld, {r: r_iv, b: b_iv})


def _refine_alg_sym_loss(fp, cb, pp, L_e, b_sym, r_sym, env, dps, b_ref_bounds):
    eps = sp.Rational(1, 10 ** (dps + 6))
    rlo, rhi = sp.polys.polytools.refine_root(fp, sp.Rational(cb[0]), sp.Rational(cb[1]), eps=eps)
    flint.ctx.dps = max(flint.ctx.dps, dps)
    r_iv = rat_interval_to_arb(sp.Rational(rlo), sp.Rational(rhi), dps=dps)
    th_lo, th_hi = env.theta_interval(eps)
    th_iv = rat_interval_to_arb(th_lo, th_hi, dps=dps)
    b_ref_iv = rat_interval_to_arb(sp.Rational(b_ref_bounds[0]), sp.Rational(b_ref_bounds[1]), dps=dps)
    b_cands = [bc for bc in _isolate_lowdeg_roots_arb(pp, b_sym, {r_sym: r_iv, env.theta_sym: th_iv}) if bc.overlaps(b_ref_iv)]
    if not b_cands:
        raise RuntimeError("Failed to refine algebraic symmetric bias inside reference enclosure")
    b_iv = b_cands[0]
    for bc in b_cands[1:]:
        b_iv = b_iv.union(bc)
    ln, ld = sp.fraction(sp.cancel(L_e))
    return _eval_sympy_poly_at_arb(ln, {r_sym: r_iv, b_sym: b_iv, env.theta_sym: th_iv}) / _eval_sympy_poly_at_arb(ld, {r_sym: r_iv, b_sym: b_iv, env.theta_sym: th_iv})


def _alg_sym_minpoly_qq(fp, cb, pp, L_e, b_sym, r_sym, env, y_sym, b_ref_bounds) -> sp.Poly | None:
    """Compute exact irreducible QQ[y_sym] factor for algebraic-parameter symmetric loss."""
    assert env.theta_minpoly is not None
    th_s = env.theta_sym
    ln, ld = sp.fraction(sp.cancel(L_e))
    eq_l = sp.expand(ln - y_sym * ld)
    p_expr = pp.as_expr()
    mp_th = env.theta_minpoly.as_expr()
    fac_r = fp.as_expr()
    ctx = flint.fmpz_mpoly_ctx.get(["b", "r", "th", "y"], flint.Ordering.degrevlex)
    syms = (b_sym, r_sym, th_s, y_sym)
    fb = _to_flint_mpoly(p_expr, ctx, syms)
    fl = _to_flint_mpoly(eq_l, ctx, syms)
    fmp = _to_flint_mpoly(mp_th, ctx, syms)
    ffac = _to_flint_mpoly(fac_r, ctx, syms)
    rb = fb.resultant(fl, 0)
    if rb.is_zero():
        return None
    rt = rb.resultant(fmp, 2)
    if rt.is_zero():
        return None
    ry = rt.resultant(ffac, 1)
    if ry.is_zero():
        return None
    deg_y = int(ry.degrees()[3])
    if deg_y <= 0:
        return None
    py = flint.fmpz_poly([int(ry[(0, 0, 0, k)]) for k in range(deg_y + 1)])
    _, facs = py.factor()
    val_iv = _refine_alg_sym_loss(fp, cb, pp, L_e, b_sym, r_sym, env, 120, b_ref_bounds)
    flint.ctx.dps = 120
    # Convert each fmpz_poly factor to sp.Poly and keep factor(s) whose Arb evaluation contains 0
    matched: list[sp.Poly] = []
    for fac_p, _ in facs:
        coeffs_i = [int(fac_p[k]) for k in range(int(fac_p.degree()) + 1)]
        sp_p = sp.Poly(sum(c * y_sym**k for k, c in enumerate(coeffs_i)), y_sym, domain=sp.QQ)
        iv_eval = _eval_sympy_poly_at_arb(sp_p.as_expr(), {y_sym: val_iv})
        if iv_eval.contains(0):
            matched.append(sp_p)
    if not matched:
        return None
    prod = sp.S.One
    for mp_p in matched:
        prod *= mp_p.as_expr()
    return sp.Poly(sp.sqf_part(prod, y_sym), y_sym, domain=sp.QQ)


def _isolate_lowdeg_roots_arb(poly_b: sp.Poly, b_sym: sp.Symbol, subs_arb: dict[sp.Symbol, flint.arb]) -> list[flint.arb]:
    """Isolate real roots of a degree <= 3 polynomial in b_sym with Arb coefficients."""
    deg = poly_b.degree()
    coeffs = [_eval_sympy_poly_at_arb(c, subs_arb) for c in reversed(poly_b.all_coeffs())]
    if deg <= 0:
        return []
    if deg == 1:
        c0, c1 = coeffs
        if c1.contains(0):
            return []
        return [-c0 / c1]
    if deg == 2:
        c0, c1, c2 = coeffs
        if c2.contains(0):
            return [] if c1.contains(0) else [-c0 / c1]
        disc = c1 * c1 - 4 * c2 * c0
        if disc < flint.arb(0):
            return []
        d_pos = disc if disc >= flint.arb(0) else flint.arb(0).union(disc.upper())
        sq = d_pos.sqrt()
        return [(-c1 - sq) / (2 * c2), (-c1 + sq) / (2 * c2)]
    # Degree 3: compute critical points of p'(b) = 0, then isolate on monotone intervals
    c0, c1, c2, c3 = coeffs
    if c3.contains(0):
        return _isolate_lowdeg_roots_arb(sp.Poly(poly_b.as_expr() - poly_b.LC() * b_sym**3, b_sym), b_sym, subs_arb)
    # Cauchy root bound: R = 1 + max(|c_i/c_3|)
    bound = flint.arb(1)
    for c in (c0, c1, c2):
        ratio = abs(c / c3)
        if ratio.upper() > bound.lower():
            bound = flint.arb(ratio.upper())
    R = float(bound.upper()) + 1.0
    # Critical points of 3*c3*b^2 + 2*c2*b + c1 = 0
    disc = 4 * c2 * c2 - 12 * c3 * c1
    pts = [-R]
    if disc.upper() >= 0:
        sq = (disc if disc.lower() >= 0 else flint.arb(0).union(disc.upper())).sqrt()
        for cp in ((-2 * c2 - sq) / (6 * c3), (-2 * c2 + sq) / (6 * c3)):
            if -R < float(cp.mid()) < R:
                pts.append(float(cp.lower()))
                pts.append(float(cp.upper()))
    pts.append(R)
    pts = sorted(set(pts))

    def _ev_b(bv: flint.arb) -> tuple[flint.arb, flint.arb]:
        val = ((c3 * bv + c2) * bv + c1) * bv + c0
        der = (3 * c3 * bv + 2 * c2) * bv + c1
        return val, der

    roots = []
    for u, v in zip(pts, pts[1:]):
        if u >= v:
            continue
        iv = flint.arb(u).union(flint.arb(v))
        vu = _ev_b(flint.arb(u))[0]
        vv = _ev_b(flint.arb(v))[0]
        if (vu > flint.arb(0) and vv > flint.arb(0)) or (vu < flint.arb(0) and vv < flint.arb(0)):
            # Check if interval is tiny (double root near critical point)
            if v - u < 1e-12 and _ev_b(iv)[0].contains(0):
                roots.append(iv)
            continue
        # Bisect + interval Newton inside [u, v]
        stk = [(u, v)]
        while stk:
            a_l, b_r = stk.pop()
            sub = flint.arb(a_l).union(flint.arb(b_r))
            val_sub, der_sub = _ev_b(sub)
            if not val_sub.contains(0):
                continue
            if b_r - a_l <= 1e-25:
                roots.append(sub)
                continue
            if not der_sub.contains(0):
                # Interval Newton step!
                mid = flint.arb(sub.mid())
                vmid = _ev_b(mid)[0]
                n_iv = mid - vmid / der_sub
                if n_iv.overlaps(sub):
                    inter = sub.intersection(n_iv)
                    if inter.rad() < sub.rad() * 0.5:
                        lo_m, hi_m = arb_to_rat_bounds(inter)
                        fl_lo, fl_hi = float(lo_m), float(hi_m)
                        if fl_lo < fl_hi and inter.rad() > 1e-25:
                            stk.append((fl_lo, fl_hi))
                        else:
                            roots.append(inter)
                        continue
            mid_f = 0.5 * (a_l + b_r)
            if a_l < mid_f < b_r:
                stk.extend([(a_l, mid_f), (mid_f, b_r)])
            else:
                roots.append(sub)
    return roots


def _is_dead_boundary_factor(F_expr: sp.Expr, fac_expr: sp.Expr, b_sym: sp.Symbol, S_expr: sp.Expr) -> bool:
    """Exact algebraic test: does fac_expr == 0 force F_expr == (1 - S) / 3 identically?"""
    q = 1 - S_expr
    diff_num = sp.fraction(sp.cancel(F_expr - q / 3))[0]
    fac_poly = sp.Poly(fac_expr, b_sym)
    diff_poly = sp.Poly(diff_num, b_sym)
    if fac_poly.degree() <= 0:
        return False
    _, rem = sp.pdiv(diff_poly, fac_poly)
    return rem.is_zero


def chamber_bivariate_elimination(
    S_val,
    I_val,
    lam_val,
    sign: int,
    code1: str,
    code2: str,
    env: ExactAlgebraicEnv | None = None,
) -> dict:
    """Eliminate b1, b2 from the primitive stationary system with branch factorization.

    Factors pb1 and pb2 BEFORE taking resultants to prevent dead-boundary factors
    (such as b1 + a = 0 in -+--) from collapsing resultants to zero. Explicitly records
    dead-boundary branches, vanishing leading coefficients, and positive-dimensional GCDs.
    """
    if env is None:
        env = ExactAlgebraicEnv.from_inputs(S_val, I_val, lam_val)

    if code1 == "----" or code2 == "----":
        return {
            "status": "DEAD_CONTINUOUS_BIAS_FAMILY",
            "reason": "Chamber ---- has F = q/3 > v independent of bias",
            "branches": [],
            "factors_1": [],
            "factors_2": [],
            "nontrivial_gcd": [],
        }

    S_rep, I_rep, lam_rep = env.S_rep, env.I_rep, env.lam_rep
    a, t, b1, b2 = sp.symbols("a t b1 b2", real=True)
    c = t**2 / a
    F1 = CHAMBER_F[code1](S_rep, a, sign * t, b1)
    F2 = CHAMBER_F[code2](S_rep, c, sign * t, b2)
    L = F1 + I_rep * F2 + 2 * lam_rep * t**2

    pb1 = sp.fraction(sp.cancel(CHAMBER_GRAD[code1][2](S_rep, a, sign * t, b1)))[0]
    pb2 = sp.fraction(sp.cancel(CHAMBER_GRAD[code2][2](S_rep, c, sign * t, b2)))[0]
    pa = sp.fraction(sp.cancel(sp.diff(L, a)))[0]
    pt = sp.fraction(sp.cancel(sp.diff(L, t)))[0]

    if env.is_rational:
        ctx = flint.fmpz_mpoly_ctx.get(["b1", "b2", "a", "t"], flint.Ordering.degrevlex)
        syms = (b1, b2, a, t)
        strip_idxs = (2, 3)
    else:
        ctx = flint.fmpz_mpoly_ctx.get(["b1", "b2", "a", "t", "_theta_alg"], flint.Ordering.degrevlex)
        syms = (b1, b2, a, t, env.theta_sym)
        strip_idxs = (2, 3)

    f_b1 = _to_flint_mpoly(pb1, ctx, syms)
    f_b2 = _to_flint_mpoly(pb2, ctx, syms)
    f_a = _to_flint_mpoly(pa, ctx, syms)
    f_t = _to_flint_mpoly(pt, ctx, syms)
    f_th = _to_flint_mpoly(env.theta_minpoly.as_expr(), ctx, syms) if not env.is_rational else None

    _, facs1 = f_b1.factor()
    _, facs2 = f_b2.factor()

    branches = []
    all_f1 = []
    all_f2 = []
    all_nontrivial_gcd = []
    dead_boundaries = []

    active_facs1 = []
    for f1, _ in facs1:
        if f1.degrees()[0] == 0:
            continue
        f1_sym = _flint_to_sympy(f1, syms)
        if _is_dead_boundary_factor(F1, f1_sym, b1, S_rep):
            dead_boundaries.append(("coord1", str(f1_sym)))
            continue
        active_facs1.append(f1)

    active_facs2 = []
    for f2, _ in facs2:
        if f2.degrees()[1] == 0:
            continue
        f2_sym = _flint_to_sympy(f2, syms)
        if _is_dead_boundary_factor(F2, f2_sym, b2, S_rep):
            dead_boundaries.append(("coord2", str(f2_sym)))
            continue
        active_facs2.append(f2)

    for f1 in active_facs1:
        for f2 in active_facs2:
            R1 = _strip_monomial_vars(f1.resultant(f_a, 0), ctx, strip_idxs)
            R2 = _strip_monomial_vars(f1.resultant(f_t, 0), ctx, strip_idxs)
            Q1 = _strip_monomial_vars(f2.resultant(R1, 1), ctx, strip_idxs) if not R1.is_zero() else R1
            Q2 = _strip_monomial_vars(f2.resultant(R2, 1), ctx, strip_idxs) if not R2.is_zero() else R2
            if f_th is not None:
                if not Q1.is_zero():
                    Q1 = _strip_monomial_vars(f_th.resultant(Q1, 4), ctx, strip_idxs)
                if not Q2.is_zero():
                    Q2 = _strip_monomial_vars(f_th.resultant(Q2, 4), ctx, strip_idxs)

            if Q1.is_zero() or Q2.is_zero():
                branches.append({
                    "f1": f1,
                    "f2": f2,
                    "pos_dim": True,
                    "Q1": Q1,
                    "Q2": Q2,
                    "gcd": Q1 if Q2.is_zero() else Q2,
                    "nontrivial_gcd": [Q1] if not Q1.is_zero() else ([Q2] if not Q2.is_zero() else []),
                    "factors_1": [],
                    "factors_2": [],
                })
                continue

            G = Q1.gcd(Q2)
            Q1p = Q1 // G
            Q2p = Q2 // G
            _, g_facs = G.factor()
            nontrivial_gcd = [
                f for f, _ in g_facs
                if not (f.degrees()[:4] in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)))
                and (f.degrees()[2] > 0 or f.degrees()[3] > 0)
            ]
            _, f1_facs = Q1p.factor()
            _, f2_facs = Q2p.factor()
            f1_list = [f for f, _ in f1_facs if f.degrees()[2] > 0 or f.degrees()[3] > 0]
            f2_list = [f for f, _ in f2_facs if f.degrees()[2] > 0 or f.degrees()[3] > 0]
            all_f1.extend(f1_list)
            all_f2.extend(f2_list)
            all_nontrivial_gcd.extend(nontrivial_gcd)
            branches.append({
                "f1": f1,
                "f2": f2,
                "pos_dim": bool(nontrivial_gcd),
                "Q1": Q1p,
                "Q2": Q2p,
                "gcd": G,
                "nontrivial_gcd": nontrivial_gcd,
                "factors_1": f1_list,
                "factors_2": f2_list,
            })

    return {
        "status": "ELIMINATED",
        "ctx": ctx,
        "syms": syms,
        "branches": branches,
        "dead_boundaries": dead_boundaries,
        "nontrivial_gcd": all_nontrivial_gcd,
        "factors_1": all_f1,
        "factors_2": all_f2,
        "pb1": pb1,
        "pb2": pb2,
        "pa": pa,
        "pt": pt,
        "L": L,
    }


def _check_chamber_feasibility_arb(
    sign: int,
    code1: str,
    code2: str,
    a_iv: flint.arb,
    t_iv: flint.arb,
    b1_iv: flint.arb,
    b2_iv: flint.arb,
) -> tuple[bool, list[str], list[str]]:
    """Verify closed chamber feasibility on Arb enclosures (returns undecided=False only if definite)."""
    z_iv = sign * t_iv
    c_iv = (t_iv * t_iv) / a_iv
    corners1 = (b1_iv, a_iv + b1_iv, z_iv + b1_iv, a_iv + z_iv + b1_iv)
    corners2 = (b2_iv, c_iv + b2_iv, z_iv + b2_iv, c_iv + z_iv + b2_iv)
    for corners, code in ((corners1, code1), (corners2, code2)):
        for val, sym in zip(corners, code):
            if sym == "+" and val < flint.arb(0):
                return False, [], []
            if sym == "-" and val > flint.arb(0):
                return False, [], []
    s1 = ["+" if v > flint.arb(0) else ("-" if v < flint.arb(0) else "0") for v in corners1]
    s2 = ["+" if v > flint.arb(0) else ("-" if v < flint.arb(0) else "0") for v in corners2]
    return True, s1, s2


def solve_chamber_box_algebraic(
    env: ExactAlgebraicEnv,
    sign: int,
    code1: str,
    code2: str,
    t_iv: flint.arb,
    a_iv: flint.arb,
    b1_iv: flint.arb,
    b2_iv: flint.arb,
    elim: dict | None = None,
) -> dict:
    """Resolve all feasible stationary roots or positive-dimensional components in a box.

    Used whenever interval Krawczyk cannot certify a box (chamber interfaces,
    singular/repeated roots, a=c seams, or positive-dimensional stationary sets).
    """
    if code1 == "----" or code2 == "----":
        return {"status": "RESOLVED_EMPTY", "roots": [], "components": []}

    if elim is None:
        elim = chamber_bivariate_elimination(env.S, env.I, env.lam, sign, code1, code2, env=env)

    a_sym, t_sym, b1_sym, b2_sym = sp.symbols("a t b1 b2", real=True)
    syms = elim["syms"]
    th_iv = env.to_arb(env.theta_expr, dps=80) if not env.is_rational else None
    t_lo_r, t_hi_r = arb_to_rat_bounds(t_iv)
    a_lo_r, a_hi_r = arb_to_rat_bounds(a_iv)

    roots_found: list[dict] = []
    components_found: list[dict] = []

    for br in elim["branches"]:
        f1_sym = _flint_to_sympy(br["f1"], syms)
        f2_sym = _flint_to_sympy(br["f2"], syms)
        f1_poly_b = sp.Poly(f1_sym, b1_sym)
        f2_poly_b = sp.Poly(f2_sym, b2_sym)

        # 1. Positive-dimensional GCD / curve components
        for g_flint in br["nontrivial_gcd"]:
            if not _eval_mpoly_at_arb(g_flint, a_iv, t_iv, th_iv).contains(0):
                continue
            g_sym = _flint_to_sympy(g_flint, syms)
            # Sample connected arcs of g(a, t) = 0 in [t_lo_r, t_hi_r] x [a_lo_r, a_hi_r]
            comp = _analyze_pos_dim_curve(
                env, sign, code1, code2, g_sym, f1_poly_b, f2_poly_b,
                elim["pa"], elim["pt"], elim["L"],
                t_lo_r, t_hi_r, a_lo_r, a_hi_r, b1_iv, b2_iv,
            )
            if comp["status"] == "UNRESOLVED":
                return {"status": "UNRESOLVED", "reason": comp["reason"]}
            components_found.extend(comp["components"])

        # 2. Zero-dimensional factor pairs intersecting (a_iv, t_iv)
        act1 = [f for f in br["factors_1"] if _eval_mpoly_at_arb(f, a_iv, t_iv, th_iv).contains(0)]
        act2 = [f for f in br["factors_2"] if _eval_mpoly_at_arb(f, a_iv, t_iv, th_iv).contains(0)]
        for fa_fl in act1:
            for fb_fl in act2:
                if fa_fl == fb_fl:
                    continue
                deg_a_min = min(int(fa_fl.degrees()[2]), int(fb_fl.degrees()[2]))
                if deg_a_min > 45:
                    return {
                        "status": "UNRESOLVED",
                        "reason": f"High-degree ({deg_a_min}) bivariate elimination in singular/interface box",
                    }
                u_t = _strip_monomial_vars(fa_fl.resultant(fb_fl, 2), elim["ctx"], (3,))
                u_a = _strip_monomial_vars(fa_fl.resultant(fb_fl, 3), elim["ctx"], (2,))
                if u_t.is_zero() or u_a.is_zero():
                    # Hidden common factor! Handle as pos-dim
                    g_common = fa_fl.gcd(fb_fl)
                    if g_common.total_degree() > 0:
                        g_sym = _flint_to_sympy(g_common, syms)
                        comp = _analyze_pos_dim_curve(
                            env, sign, code1, code2, g_sym, f1_poly_b, f2_poly_b,
                            elim["pa"], elim["pt"], elim["L"],
                            t_lo_r, t_hi_r, a_lo_r, a_hi_r, b1_iv, b2_iv,
                        )
                        if comp["status"] == "UNRESOLVED":
                            return {"status": "UNRESOLVED", "reason": comp["reason"]}
                        components_found.extend(comp["components"])
                    continue

                _, ut_facs = u_t.factor()
                _, ua_facs = u_a.factor()
                # Also include vanishing leading coefficients lc_a(fa_fl) and lc_a(fb_fl) to avoid dropping singular fibers
                fa_sym = _flint_to_sympy(fa_fl, syms)
                fb_sym = _flint_to_sympy(fb_fl, syms)
                lc_t_exprs = []
                for f_expr in (fa_sym, fb_sym):
                    fp_a = sp.Poly(f_expr, a_sym)
                    if fp_a.degree() > 0:
                        lc = fp_a.LC()
                        if sp.Poly(lc, t_sym).degree() > 0:
                            lc_t_exprs.append(lc)

                t_polys_seen: set = set()
                t_boxes: list[tuple[sp.Poly, tuple[sp.Rational, sp.Rational]]] = []
                candidate_t_exprs = [_flint_to_sympy(uf, syms) for uf, _ in ut_facs if int(uf.degrees()[3]) > 0]
                for lc_e in lc_t_exprs:
                    for lc_f, _ in sp.factor_list(lc_e, t_sym)[1]:
                        if sp.degree(lc_f, t_sym) > 0:
                            candidate_t_exprs.append(lc_f)
                for uf_sym in candidate_t_exprs:
                    upoly = sp.Poly(uf_sym, t_sym, domain=sp.QQ).monic()
                    if upoly in t_polys_seen:
                        continue
                    t_polys_seen.add(upoly)
                    if upoly.count_roots(t_lo_r, t_hi_r) == 0:
                        continue
                    for box, _ in sp.polys.polytools.intervals(upoly, inf=t_lo_r, sup=t_hi_r, eps=sp.Rational(1, 10**30)):
                        t_boxes.append((upoly, (sp.Rational(box[0]), sp.Rational(box[1]))))

                a_boxes: list[tuple[sp.Poly, tuple[sp.Rational, sp.Rational]]] = []
                for af, _ in ua_facs:
                    if int(af.degrees()[2]) <= 0:
                        continue
                    af_sym = _flint_to_sympy(af, syms)
                    apoly = sp.Poly(af_sym, a_sym, domain=sp.QQ)
                    if apoly.count_roots(a_lo_r, a_hi_r) == 0:
                        continue
                    for box, _ in sp.polys.polytools.intervals(apoly, inf=a_lo_r, sup=a_hi_r, eps=sp.Rational(1, 10**30)):
                        a_boxes.append((apoly, (sp.Rational(box[0]), sp.Rational(box[1]))))

                L_num, L_den = sp.fraction(sp.cancel(elim["L"]))

                for t_poly, t_b in t_boxes:
                    tr_iv = rat_interval_to_arb(t_b[0], t_b[1], dps=80)
                    for a_poly, a_b in a_boxes:
                        ar_iv = rat_interval_to_arb(a_b[0], a_b[1], dps=80)
                        if not (_eval_sympy_poly_at_arb(fa_sym, {a_sym: ar_iv, t_sym: tr_iv}).contains(0) and _eval_sympy_poly_at_arb(fb_sym, {a_sym: ar_iv, t_sym: tr_iv}).contains(0)):
                            continue
                        sub_at = {a_sym: ar_iv, t_sym: tr_iv}
                        if not env.is_rational:
                            assert th_iv is not None
                            sub_at[env.theta_sym] = th_iv
                        b1_cands = _isolate_lowdeg_roots_arb(f1_poly_b, b1_sym, sub_at)
                        b2_cands = _isolate_lowdeg_roots_arb(f2_poly_b, b2_sym, sub_at)
                        for b1_cand in b1_cands:
                            if not b1_cand.overlaps(b1_iv):
                                continue
                            for b2_cand in b2_cands:
                                if not b2_cand.overlaps(b2_iv):
                                    continue
                                sub_all = {**sub_at, b1_sym: b1_cand, b2_sym: b2_cand}
                                if not (_eval_sympy_poly_at_arb(elim["pa"], sub_all).contains(0) and _eval_sympy_poly_at_arb(elim["pt"], sub_all).contains(0)):
                                    continue
                                feas, s1, s2 = _check_chamber_feasibility_arb(sign, code1, code2, ar_iv, tr_iv, b1_cand, b2_cand)
                                if not feas:
                                    continue
                                l_iv = _eval_sympy_poly_at_arb(L_num, sub_all) / _eval_sympy_poly_at_arb(L_den, sub_all)
                                roots_found.append({
                                    "kind": "ALGEBRAIC_ISOLATED_ROOT",
                                    "sign": sign,
                                    "chambers": (code1, code2),
                                    "t_iv": tr_iv,
                                    "a_iv": ar_iv,
                                    "b1_iv": b1_cand,
                                    "b2_iv": b2_cand,
                                    "L_iv": l_iv,
                                    "t_poly": str(t_poly.as_expr()),
                                    "a_poly": str(a_poly.as_expr()),
                                    "corner_signs": (s1, s2),
                                    "value_spec": AlgebraicValueSpec(
                                        kind="arb_only",
                                        arb_fn=lambda dps, tp=t_poly, tb=t_b, ap=a_poly, ab=a_b, f1p=f1_poly_b, f2p=f2_poly_b, pa_e=elim["pa"], pt_e=elim["pt"], ln=L_num, ld=L_den, b1_ref=b1_cand, b2_ref=b2_cand: _refine_isolated_4d_loss(
                                            env, tp, tb, ap, ab, f1p, f2p, pa_e, pt_e, ln, ld, b1_ref, b2_ref, a_sym, t_sym, b1_sym, b2_sym, dps
                                        ),
                                    ),
                                })

    # Independent univariate projection roots plus interval residuals do not
    # prove a common multivariate zero, nor completeness of exceptional fibers.
    return {"status": "UNRESOLVED", "roots": roots_found, "components": components_found,
            "reason": "Projection candidates lack independently replayable common-root existence and exhaustive fiber certificates"}


def _refine_isolated_4d_loss(env, tp, tb, ap, ab, f1p, f2p, pa_e, pt_e, ln, ld, b1_ref, b2_ref, a_s, t_s, b1_s, b2_s, dps):
    eps = sp.Rational(1, 10 ** (dps + 6))
    tlo, thi = sp.polys.polytools.refine_root(tp, tb[0], tb[1], eps=eps)
    alo, ahi = sp.polys.polytools.refine_root(ap, ab[0], ab[1], eps=eps)
    flint.ctx.dps = max(flint.ctx.dps, dps)
    tr_iv = rat_interval_to_arb(sp.Rational(tlo), sp.Rational(thi), dps=dps)
    ar_iv = rat_interval_to_arb(sp.Rational(alo), sp.Rational(ahi), dps=dps)
    sub_at = {a_s: ar_iv, t_s: tr_iv}
    if not env.is_rational:
        th_lo, th_hi = env.theta_interval(eps)
        sub_at[env.theta_sym] = rat_interval_to_arb(th_lo, th_hi, dps=dps)
    b1_cands = [b for b in _isolate_lowdeg_roots_arb(f1p, b1_s, sub_at) if b.overlaps(b1_ref)]
    b2_cands = [b for b in _isolate_lowdeg_roots_arb(f2p, b2_s, sub_at) if b.overlaps(b2_ref)]
    vals = []
    for b1c in b1_cands:
        for b2c in b2_cands:
            sub_all = {**sub_at, b1_s: b1c, b2_s: b2c}
            if _eval_sympy_poly_at_arb(pa_e, sub_all).contains(0) and _eval_sympy_poly_at_arb(pt_e, sub_all).contains(0):
                vals.append(_eval_sympy_poly_at_arb(ln, sub_all) / _eval_sympy_poly_at_arb(ld, sub_all))
    if not vals:
        raise RuntimeError("Failed to refine isolated 4D algebraic root")
    u = vals[0]
    for v in vals[1:]:
        u = u.union(v)
    return u


def _analyze_pos_dim_curve(*args, **kwargs) -> dict:
    """Do not promote sampled arcs to an exhaustive component certificate."""
    return {"status": "UNRESOLVED", "components": [],
            "reason": "Curve sampling misses vertical/singular fibers; exact lifted component identities and exhaustive real coverage are required"}


def _sample_pos_dim_curve(
    env: ExactAlgebraicEnv,
    sign: int,
    code1: str,
    code2: str,
    g_sym: sp.Expr,
    f1_poly_b: sp.Poly,
    f2_poly_b: sp.Poly,
    pa_expr: sp.Expr,
    pt_expr: sp.Expr,
    L_expr: sp.Expr,
    t_lo_r: sp.Rational,
    t_hi_r: sp.Rational,
    a_lo_r: sp.Rational,
    a_hi_r: sp.Rational,
    b1_iv: flint.arb,
    b2_iv: flint.arb,
) -> dict:
    """Historical sampling heuristic, retained for counterexample reproduction only.

    Samples prove neither exhaustiveness nor constancy on a lifted component.
    An empty sample list is not an emptiness certificate.
    """
    a_sym, t_sym, b1_sym, b2_sym = sp.symbols("a t b1 b2", real=True)
    if not env.is_rational:
        return {"status": "UNRESOLVED", "reason": "Positive-dimensional component with irrational parameters"}
    g_poly = sp.Poly(g_sym, a_sym, t_sym, domain=sp.QQ)
    # Critical points of t-projection on g = 0
    if g_poly.degree(a_sym) > 0:
        crit_t = sp.resultant(g_sym, sp.diff(g_sym, a_sym), a_sym)
        t_cuts = {t_lo_r, t_hi_r}
        for fac, _ in sp.factor_list(crit_t, t_sym)[1]:
            if sp.degree(fac, t_sym) > 0:
                for iv, _ in sp.polys.polytools.intervals(sp.Poly(fac, t_sym, domain=sp.QQ), inf=t_lo_r, sup=t_hi_r):
                    t_cuts.add((sp.Rational(iv[0]) + sp.Rational(iv[1])) / 2)
        sorted_cuts = sorted(t_cuts)
    else:
        # Vertical line in t: g(t) = 0
        sorted_cuts = [t_lo_r, t_hi_r]

    components = []
    L_num, L_den = sp.fraction(sp.cancel(L_expr))
    for u_t, v_t in zip(sorted_cuts, sorted_cuts[1:]):
        if u_t >= v_t:
            continue
        t_mid = (u_t + v_t) / 2
        g_at_t = sp.Poly(g_sym.subs(t_sym, t_mid), a_sym, domain=sp.QQ)
        if g_at_t.is_zero:
            continue
        for a_box, _ in sp.polys.polytools.intervals(g_at_t, inf=a_lo_r, sup=a_hi_r, eps=sp.Rational(1, 10**25)):
            ar_iv = rat_interval_to_arb(sp.Rational(a_box[0]), sp.Rational(a_box[1]), dps=80)
            tr_iv = rat_to_arb(t_mid, dps=80)
            sub_at = {a_sym: ar_iv, t_sym: tr_iv}
            b1_cands = _isolate_lowdeg_roots_arb(f1_poly_b, b1_sym, sub_at)
            b2_cands = _isolate_lowdeg_roots_arb(f2_poly_b, b2_sym, sub_at)
            for b1_c in b1_cands:
                for b2_c in b2_cands:
                    sub_all = {**sub_at, b1_sym: b1_c, b2_sym: b2_c}
                    if not (_eval_sympy_poly_at_arb(pa_expr, sub_all).contains(0) and _eval_sympy_poly_at_arb(pt_expr, sub_all).contains(0)):
                        continue
                    feas, s1, s2 = _check_chamber_feasibility_arb(sign, code1, code2, ar_iv, tr_iv, b1_c, b2_c)
                    if not feas:
                        continue
                    l_iv = _eval_sympy_poly_at_arb(L_num, sub_all) / _eval_sympy_poly_at_arb(L_den, sub_all)
                    components.append({
                        "kind": "POSITIVE_DIMENSIONAL_COMPONENT",
                        "sign": sign,
                        "chambers": (code1, code2),
                        "curve_equation": str(g_sym),
                        "sample_t": str(t_mid),
                        "sample_a_interval": str(ar_iv),
                        "L_iv": l_iv,
                        "corner_signs": (s1, s2),
                        "value_spec": AlgebraicValueSpec(
                            kind="arb_only",
                            arb_fn=lambda dps, gp=g_at_t, ab=a_box, tm=t_mid, f1p=f1_poly_b, f2p=f2_poly_b, pa_e=pa_expr, pt_e=pt_expr, ln=L_num, ld=L_den, b1r=b1_c, b2r=b2_c: _refine_posdim_sample(
                                gp, ab, tm, f1p, f2p, pa_e, pt_e, ln, ld, b1r, b2r, a_sym, t_sym, b1_sym, b2_sym, dps
                            ),
                        ),
                    })
    return {"status": "UNVERIFIED_SAMPLES", "components": components}


def _refine_posdim_sample(gp, ab, tm, f1p, f2p, pa_e, pt_e, ln, ld, b1r, b2r, a_s, t_s, b1_s, b2_s, dps):
    eps = sp.Rational(1, 10 ** (dps + 6))
    alo, ahi = sp.polys.polytools.refine_root(gp, sp.Rational(ab[0]), sp.Rational(ab[1]), eps=eps)
    flint.ctx.dps = max(flint.ctx.dps, dps)
    ar_iv = rat_interval_to_arb(sp.Rational(alo), sp.Rational(ahi), dps=dps)
    tr_iv = rat_to_arb(tm, dps=dps)
    sub_at = {a_s: ar_iv, t_s: tr_iv}
    b1_c = [b for b in _isolate_lowdeg_roots_arb(f1p, b1_s, sub_at) if b.overlaps(b1r)][0]
    b2_c = [b for b in _isolate_lowdeg_roots_arb(f2p, b2_s, sub_at) if b.overlaps(b2r)][0]
    sub_all = {**sub_at, b1_s: b1_c, b2_s: b2_c}
    return _eval_sympy_poly_at_arb(ln, sub_all) / _eval_sympy_poly_at_arb(ld, sub_all)


def certify_root_algebraic_match(
    S_val,
    I_val,
    lam_val,
    sign: int,
    code1: str,
    code2: str,
    t_iv: flint.arb,
    a_iv: flint.arb,
    b1_iv: flint.arb,
    b2_iv: flint.arb,
    outer_box: list[flint.arb] | None = None,
    env: ExactAlgebraicEnv | None = None,
) -> dict:
    """Attach an exact algebraic description to a Krawczyk-isolated unique 4D root box."""
    if env is None:
        env = ExactAlgebraicEnv.from_inputs(S_val, I_val, lam_val)

    # First: if I == 1 and symmetric candidate overlaps, match exact symmetric univariate polynomial
    if env.exact_sign(env.I - 1) == 0 and sign == -1 and code1 == code2:
        if a_iv.overlaps(t_iv) and b1_iv.overlaps(b2_iv):
            cands = symmetric_exact_candidates(env.S, env.I, env.lam, eps=sp.Rational(1, 10**45), env=env)
            for cand in cands:
                if not cand.get("feasible") or cand.get("status") != "EXACT_ALGEBRAIC_ROOT":
                    continue
                r_lo, r_hi = cand["r_interval"]
                r_iv = rat_interval_to_arb(r_lo, r_hi, dps=80)
                bl, bh = cand["bias_interval"]
                b_iv = rat_interval_to_arb(bl, bh, dps=80)
                if t_iv.overlaps(r_iv) and a_iv.overlaps(r_iv) and b1_iv.overlaps(b_iv) and b2_iv.overlaps(b_iv):
                    # Verify (r_iv, r_iv, b_iv, b_iv) lies inside outer_box (where Krawczyk proved uniqueness!)
                    check_t = outer_box[0] if outer_box else t_iv
                    check_a = outer_box[1] if outer_box else a_iv
                    check_b1 = outer_box[2] if outer_box else b1_iv
                    check_b2 = outer_box[3] if outer_box else b2_iv
                    inside = (
                        check_t.contains(r_iv)
                        and check_a.contains(r_iv)
                        and check_b1.contains(b_iv)
                        and check_b2.contains(b_iv)
                    )
                    if inside:
                        return {
                            "match_type": "EXACT_SYMMETRIC_UNIVARIATE",
                            "polynomial_r": str(cand["polynomial_r"]),
                            "r_interval": [str(r_lo), str(r_hi)],
                            "bias_rational_function": str(cand["bias_rational_function"]),
                            "loss_interval": [str(x) for x in cand["loss_interval"]],
                            "symmetric": True,
                            "value_spec": cand["value_spec"],
                        }

    # General chamber: compute factored bivariate elimination and select active factors
    elim = chamber_bivariate_elimination(env.S, env.I, env.lam, sign, code1, code2, env=env)
    th_iv = env.to_arb(env.theta_expr, dps=80) if not env.is_rational else None
    act1 = [f for f in elim["factors_1"] if _eval_mpoly_at_arb(f, a_iv, t_iv, th_iv).contains(0)]
    act2 = [f for f in elim["factors_2"] if _eval_mpoly_at_arb(f, a_iv, t_iv, th_iv).contains(0)]

    res_info: dict = {
        "match_type": "EXACT_BIVARIATE_SYSTEM",
        "chamber_pair": (int(sign), code1, code2),
        "nontrivial_gcd_count": int(len(elim["nontrivial_gcd"])),
        "active_factor_degrees_1": [[int(d) for d in f.degrees()[2:4]] for f in act1],
        "active_factor_degrees_2": [[int(d) for d in f.degrees()[2:4]] for f in act2],
        "symmetric": False,
    }
    if len(act1) == 1 and len(act2) == 1:
        f1, f2 = act1[0], act2[0]
        if max(int(f1.degrees()[2]), int(f2.degrees()[2])) <= 12:
            uni = f1.resultant(f2, 2)
            _, u_facs = uni.factor()
            active_u = [uf for uf, _ in u_facs if _eval_mpoly_at_arb(uf, a_iv, t_iv, th_iv).contains(0)]
            if len(active_u) == 1:
                t_sym = sp.Symbol("t", real=True)
                upoly_coeffs = {int(m[3]): int(c) for m, c in zip(active_u[0].monoms(), active_u[0].coeffs())}
                poly_t = sum(c * t_sym**d for d, c in upoly_coeffs.items())
                res_info["match_type"] = "EXACT_UNIVARIATE_T"
                res_info["polynomial_t"] = str(poly_t)
    return res_info
