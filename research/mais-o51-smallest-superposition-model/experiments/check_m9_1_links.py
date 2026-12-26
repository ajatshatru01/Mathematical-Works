"""Independent exact comparisons of the audited Lean expressions with chamber formulas.

These tests are external algebraic checks. They add no Lean proofs.
"""
import ast
import sympy as sp
from algebraic_candidates import chamber_F
from check_m8_1_objective import original
from fractions import Fraction as Q


def check(expr, label):
    if sp.cancel(expr) != 0:
        raise ValueError(label)


def arithmetic(text, symbols):
    """Read only the integer polynomial/rational fragment occurring in the audited source."""
    def visit(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name):
            return symbols[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -visit(node.operand)
        if isinstance(node, ast.BinOp):
            fn = {ast.Add: sp.Add, ast.Sub: lambda a, b: a-b, ast.Mult: sp.Mul,
                  ast.Div: lambda a, b: a/b, ast.Pow: sp.Pow}[type(node.op)]
            return fn(visit(node.left), visit(node.right))
        raise ValueError("Unsupported syntax")
    return visit(ast.parse(text.strip().replace("^", "**").replace(" : ℝ", ""), mode="eval").body)


def comparisons(headers, progress):
    a, t, b, n, x, s, S, w, k, u = sp.symbols("a t b n x s S w k u")
    q = 1-S
    syms = dict(ap=a, bm=t, bn=n, x=x, s=s, S=S, q=q, w=w, k=k, u=u, m=n, α=a, β=t)
    passed = []

    def positive(name, i=0):
        part = headers[name].rsplit(") : ", 1)[1].split(" ∧ ")[i]
        if part.startswith("0 < "):
            return arithmetic(part[4:], syms)
        if part.endswith(" < 0"):
            return -arithmetic(part[:-4], syms)
        raise ValueError(part)

    def equal(label, lhs, rhs):
        check(lhs-rhs, label)
        passed.append(label)
        progress(label, len(passed))

    mixed = chamber_F(S, a, -t, b, "++--")
    common = chamber_F(S, a, -t, b, "++-+")
    equal("mixed bias at zero", -3*t*mixed.diff(b).subs(b, 0), positive("bias_pos_deriv_ppmm"))
    equal("common bias at zero", -common.diff(b).subs(b, 0), q*positive("bias_pos_deriv_ppmp"))
    equal("common off-shell", (common.diff(t)+q*common.diff(b)/2).subs(b, t-u)*12*a*a*t*t,
          q*positive("ppmp_ap_ge1_offshell"))
    affine = chamber_F(S, a, -t, (1-a+t)*q/2, "++++")
    gap = headers["ppmm_gap_lower_bound"].rsplit(") : ", 1)[1].split(" < ")[1]
    equal("affine optimum gap", mixed.subs(b, t-u)-affine, arithmetic(gap, syms))
    sub = {a: x*s, b: (1-x)*s}
    equal("mixed bias numerator", (t*mixed.diff(b)).subs(sub),
          positive("ppmm_df_dbp_pos_on_dF_dbm_le_zero"))
    equal("mixed interference numerator", (12*t**2*mixed.diff(t)).subs(sub),
          q*(q*positive("ppmm_neg_P0_pos")-4*((1-x)*s)**3))
    pos = chamber_F(S, a, t, -n, "-+-+")
    equal("positive interference", 3*a*a*pos.diff(n), q*positive("l5c_mpmp_ap_le1_mono"))

    def radial(f):
        return 2*a*f.diff(a)+t*f.diff(t)

    f = chamber_F(S, a, -t, -n, "-+--")
    window = 3*S*t*(2*a-(a+1)*w)+q*w*(3*a-(a+1)*w)
    equal("single corner stationarity", 3*a*a*t*f.diff(n).subs(n, a-w), w*q*window)
    equal("single corner interference", 12*a*a*t*t*f.diff(t).subs(n, a-w),
          positive("mpmm_deriv_signs"))
    t0 = q*w*(3*a-(a+1)*w)/(3*S*((a+1)*w-2*a))
    equal("single corner radial", 12*a*a*radial(f).subs(n, a-w).subs(t, t0),
          positive("mpmm_deriv_signs", 1))

    f = chamber_F(S, a, -t, -n, "-+-+")
    f1, d, minus_N, minus_C, minus_H = [positive("mpmp_signs_pos", i) for i in range(5)]
    sub = {a: t+n+k}
    equal("two corner stationarity", (3*a*a*f.diff(n)).subs(sub), -q*(S*t*d-minus_N))
    equal("two corner q", t*d-minus_N, 3*(t+k)*f1)
    sub[S] = minus_N/(t*d)
    equal("two corner interference", sp.cancel(4*t*t*a*a*f.diff(t)).subs(sub)*d*d,
          3*(t+k)**2*f1**2*minus_C)
    equal("two corner radial", sp.cancel(4*t*a*a*radial(f)).subs(sub)*d*d,
          (t+k)**2*(t+n+k-1)*f1*minus_H)

    # Independent atom-plus-piecewise integration at the witness weights and biases.
    delta = original(Q(1, 2), Q(1), Q(1, 100), Q(1), -Q(1, 10), Q(1, 40), Q(109, 400))-Q(5, 48)
    equal("half trial", sp.Rational(delta), -sp.Rational(4741, 30720000))
    witness = headers["exact_witness_half"].split(" : ", 1)[1]
    first, second = witness.split(" ∧ ")
    lhs, rhs = first.split(" = ")
    for label, expr in [("witness left", lhs), ("witness right", rhs),
                        ("witness sign", second.removesuffix(" < 0"))]:
        equal(label, arithmetic(expr, syms), sp.Rational(delta))
    return passed
