"""M8.5 selection audit. Synthetic relations test control flow, not model occurrence."""
import hashlib
import json
import sys
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"solver"))
from progress_log import stage, emit
import sympy as sp
import z3
import critical_minimizer_graph as cg
import critical_graph_ray as ray
import inverse_critical_selector_v2 as inv
import algebraic_fiber_v2 as fibers
from mais_classify_v3 import point
from check_m8_3_master import polynomials, h
from exact_event_cells import atom, both, either
from disappearance_selector import read_value
from critical_value_selector import number

Q, R = sp.Rational, z3.RealVal
REPORT = ROOT/"certificates/milestone-8-5-selection-v1.json"


def ok(cond, msg):
    if not cond:
        raise ValueError(msg)


def reject(test, *args):
    try:
        test(*args)
    except ValueError:
        return
    raise RuntimeError("Invalid result accepted")


def real(text):
    return z3.simplify(number(read_value(text)))


def eq(a, b):
    ok(z3.is_true(z3.simplify(a == b)), "Unequal exact values")


def to_z3(node):
    # Only used for the linear fixtures below. Preserve all quantifier scopes.
    k, xs = node.kind, node.args
    if k == "atom":
        p, relation = xs
        syms = sorted(p.free_symbols, key=str)
        if syms:
            linear = sp.Poly(p, *syms)
            ok(linear.total_degree() <= 1, "Nonlinear fixture")
            y = sum((R(str(linear.coeff_monomial(s)))*z3.Real(str(s)) for s in syms),
                    R(str(linear.coeff_monomial(1))))
        else:
            y = R(str(p))
        return {"=":y == 0, "<":y < 0, ">":y > 0, "<=":y <= 0, ">=":y >= 0}[relation]
    if k in ("exists","forall"):
        return (z3.Exists if k == "exists" else z3.ForAll)(
            [z3.Real(str(s)) for s in xs[0]], to_z3(xs[1]))
    return {"not":z3.Not, "or":z3.Or, "and":z3.And}[k](*(to_z3(x) for x in xs))


def predicate(importance, levels, omit=False):
    # Keep the production value and ray logic. Supply just the input relation.
    S, I = Q(1,2), Q(importance)
    A = min(1,I)*Q(5,48)
    candidates = [(A*mult, (-1, i+1, Q(1,2), Q(1,4), Q(1,3)))
                  for i, mult in enumerate(levels)]
    def relation(self, x, u, *_):
        def row(loss, item):
            return both(atom(u-loss), *(atom(k-v) for k,v in zip(x, item)))
        # Repeat the first chart occurrence deliberately.
        return either(*(row(m, y) for m,y in candidates+candidates[:1]))
    with patch.object(cg.Classification, "candidate", relation):
        formula, coords, _ = ray.graph(S,I)
    best = min([A]+[m for m,_ in candidates])
    winners = [item for m,item in candidates if m == best]
    if best == A:
        if I <= 1:
            winners.append((0,1,0,0,Q(1,4)))
        if I >= 1:
            winners.append((0,0,0,Q(1,4),0))
    if omit:
        winners.pop()
    penalty,u,*x = [z3.Real(str(k)) for k in coords]
    target = z3.And(penalty>0, u==R(str(best)), z3.Or(*[
        z3.And(*[k==R(str(y)) for k,y in zip(x,item)]) for item in winners]))
    solver = z3.SolverFor("LRA")
    solver.add(z3.Xor(to_z3(formula), target))
    result = solver.check()
    if result == z3.unknown:
        raise RuntimeError("Unresolved quantified fixture")
    ok(result == z3.unsat, "Minimum or full set mismatch")


def axes(report, importance, loss, counts):
    eq(real(report["minimum_loss"]), loss)
    rows = report["axes"]
    ok(len(rows) == counts and report["configurations"] == counts and
       report["nonaxis_orbits"] == 0, "Wrong axis multiplicity")
    expected = []
    for feature in ([1] if importance<1 else [2] if importance>1 else [1,2]):
        for sign in (-1,1):
            expected.append((sign,0,0,Q(1,4)) if feature==1 else (0,sign,Q(1,4),0))
    for row, ref in zip(rows,expected):
        for got, want in zip(row["weights"]+row["biases"],ref):
            eq(real(got), R(str(want)))


def axis_tests():
    for i, den in [(Q(1,2),96),(Q(1),48),(Q(2),48),(Q(1,100),4800),(Q(100),48)]:
        penalty = Q(1,100000) if i in (Q(100),Q(1,100)) else Q(5,den)
        res = point(["1/2",str(i),str(penalty)], None, "inverse")
        axes(res, i, R(5)/den, 4 if i==1 else 2)
    res = point(["1/2","[[2,0,-1],2]","1"],None,"inverse")
    axes(res, Q(1,2), 5*z3.Sqrt(2)/96, 2)
    reject(axes, res, Q(1,2), 5*z3.Sqrt(2)/96, 4)


def cap_tests():
    x = z3.Real("root")
    p = (x-1)**2
    for k in range(2,10):
        p *= x-k
    results = []
    for limit in (0,8,9):
        geo = fibers.geometry([p==0], (x,), limit)
        ok(geo["count"] == 9 and geo["dimension"] == 0, "Incorrect distinct root count")
        ok(sorted(real(pt[0]).as_long() for pt in geo["points"]) == list(range(1,10)),
           "Partial or duplicate fiber returned")
        results.append(geo["method"])
    ok(results[:2] == ["exact CAD"]*2 and "enumeration" in results[2], "Cap handling")
    for limit in (0,8):
        geo = fibers.geometry([x*x == 2, x>0], (x,), limit)
        ok(geo["count"] == 1, "Lost algebraic section")
        eq(real(geo["points"][0][0]), z3.Sqrt(2))
    return results


def synthetic_rows(i, tie):
    # Fixed rational shapes. K, B encode artificial levels, not model coefficients.
    axis, q = R(5)/48, R(1)/2
    m = R(i)
    charts = []
    for j, (orientation, code) in enumerate([(0,"++--"),(0,"++-+"),(0,"++++"),
                                             (1,"++--"),(1,"++-+"),(1,"++++")]):
        d, f, g = z3.Reals("D F G")
        factor = m if orientation else R(1)
        affine = code == "++++"
        dd = R(1) if j == 1 else R(1)/2
        ff = R(1)/3
        tests = [(d-dd)**2==0, f==ff]
        if not affine:
            tests.append(g == (ff if j == 1 else R(0) if j == 4 else R(1)/2))
        rho = R(4)/7 if affine else R(1)/4
        level = axis if tie or j == 2 else axis/2 if j in (0,3,5) else axis/4
        # The best occurs in an earlier chart and a later chart.
        charts.append(dict(orientation=orientation, code=code,
            variables=(d,f) if affine else (d,f,g), tests=tests,
            m=factor, q=q, K=R(1), D=R(1), N=rho, B=(1-level/factor)/rho))
    return charts,axis,(R(1)/2,m,R(1)/100)


class Checkpoint:
    """Capture small synthetic test checkpoints in memory."""
    def write_text(self, text, **_):
        ok(json.loads(text)["status"] == "partial", "Wrong checkpoint status")


def recovery(report, tie, orient):
    best = R(5)/48 if tie else R(5)/192
    eq(real(report["minimum_loss"]),best)
    winners = list(range(6)) if tie else [1,4]
    axis_count = (4 if orient==1 else 2) if tie else 0
    ok(len(report["axes"]) == axis_count and report["nonaxis_orbits"] == len(winners)
       and report["configurations"] == 2*len(winners)+axis_count, "Incorrect count")
    ok([row["chart"] for row in report["winning_fibers"]] == winners, "Lost tie")
    for fiber in report["winning_fibers"]:
        j = fiber["chart"]
        row, = fiber["isolated_orbits"]
        ok(row["also_include_simultaneous_weight_reversal"], "Missing sign")
        w1,w2,b1,b2 = [real(x) for x in row["weights"]+row["biases"]]
        if j >= 3:
            w1,w2,b1,b2 = w2,w1,b2,b1
        d = R(1) if j == 1 else R(1)/2
        rho = R(4)/7 if j in (2,5) else R(1)/4
        eq(w1,z3.Sqrt(rho))
        eq(w2,-d*w1)
        eq(b1,rho*d/3)
        expected = {0:R(1)/32,1:R(1)/12,2:R(2)/7,3:R(1)/32,4:R(1)/16,5:R(2)/7}
        eq(b2,expected[j])
        label = ray.labels(["1","0","(- 1)",real_square(row["weights"][0]),
                            z3.simplify(rho*d).sexpr(),*row["biases"]])
        ok(row["strong_feature"] == label["strong_feature"] and
           fiber["physical_chambers"] == label["physical_chambers"], "Wrong labels")


def real_square(text):
    x = real(text)
    return z3.simplify(x*x).sexpr()


def synthetic():
    for importance,tie in [(1,True),(2,True),(1,False)]:
        with patch.object(inv,"build",return_value=synthetic_rows(importance,tie)):
            report = inv.select([],Checkpoint())
        recovery(report,tie,importance)
        ok(len(report["critical_value_history"]) == (0 if tie else 2), "Wrong descent sequence")
    reject(recovery,dict(report,configurations=2),False,1)
    reject(recovery,dict(report,winning_fibers=report["winning_fibers"][:1]),False,1)


def exact_point():
    """Substitute the inherited M1 winner into every actual chart predicate."""
    args = ["1/2","1","1/100"]
    charts,_,_ = inv.build(args)
    U,V,P = polynomials((ROOT/"results/milestone-8-3-master-theorem.md").read_text(encoding="utf8"))
    poly = sp.Poly(P, h, domain=sp.QQ)
    (lo,hi), = [interval for interval,m in poly.intervals(
                 inf=Q(18,100),sup=Q(19,100),eps=Q(1,10**40))]
    def sign_at_root(expr):
        z = sp.Poly(expr,h,domain=sp.QQ).rem(poly)
        if z.is_zero:
            return 0
        ok(z.count_roots(lo,hi)==0, "Cannot separate polynomial sign")
        return int(sp.sign(z.eval(lo)))
    def term(t):
        if z3.is_rational_value(t):
            return Q(t.numerator_as_long(),t.denominator_as_long())
        if z3.is_const(t):
            return {"shape_d":sp.S.One,"shape_f":h,"shape_g":h}[str(t)]
        k = t.decl().kind()
        xs = [term(x) for x in t.children()]
        if k == z3.Z3_OP_ADD: return sum(xs)
        if k == z3.Z3_OP_MUL: return sp.prod(xs)
        if k == z3.Z3_OP_SUB: return xs[0]-sum(xs[1:])
        if k == z3.Z3_OP_UMINUS: return -xs[0]
        if k == z3.Z3_OP_POWER: return xs[0]**xs[1]
        if k == z3.Z3_OP_DIV: return xs[0]/xs[1]
        raise ValueError(str(t.decl()))
    def test(t):
        if z3.is_true(t) or z3.is_false(t): return z3.is_true(t)
        if z3.is_not(t): return not test(t.arg(0))
        z = sign_at_root(term(t.arg(0))-term(t.arg(1)))
        return {z3.Z3_OP_EQ:z==0, z3.Z3_OP_LE:z<=0, z3.Z3_OP_LT:z<0,
                z3.Z3_OP_GE:z>=0, z3.Z3_OP_GT:z>0}[t.decl().kind()]
    owners = []
    for i,c in enumerate(charts):
        tests = c["tests"]
        D,F = c["variables"][:2]
        for at, allowed in [(R(0),False),(R(1)/2,True),(R(1),i in (1,2))]:
            ok(z3.is_true(z3.simplify(z3.substitute(z3.And(*tests[:2]),(D,at)))) == allowed,
               "Orientation or d boundary error")
        if c["code"]!="++++":
            G = c["variables"][2]
            for at, allowed in [(R(0),i in (1,4)),(R(1)/2,True),(R(1),False)]:
                ok(z3.is_true(z3.simplify(z3.substitute(z3.And(*tests[11:13]),(G,at)))) == allowed,
                   "Seam ownership error")
        passed = [test(condition) for condition in tests]
        if all(passed):
            owners.append(i)
            N,D,K,B,m = [term(c[k]) for k in ("N","D","K","B","m")]
            ok(sign_at_root(2*U*N-V*D)==0, "Incorrect winner scale")
            ok(sign_at_root(2400*U*m*(K*D-N*B)-(800*U-V**2)*D)==0,
               "Incorrect winner loss")
        emit("model-chart", completed=i+1,total=6,accepted=all(passed))
    ok(owners == [1], "M1 candidate lost or duplicated")
    return owners


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("minimum-and-ray-quantifiers"):
        reject(predicate,1,[1],True)
        reject(predicate,2,[Q(1,2),Q(1,2)],True)
        for i in (Q(1,2),1,2):
            for vals in ([],[2],[1],[1,1,2],[Q(1,2),2,1],[Q(1,2),Q(1,2),1]):
                predicate(i,vals)
    with stage("actual-axis-shortcuts"):
        axis_tests()
    with stage("fiber-geometry"):
        methods = cap_tests()
    with stage("synthetic-recovery"):
        synthetic()
    with stage("certified-point-in-production-charts"):
        owners = exact_point()
    paths = ["solver/"+p+".py" for p in ["inverse_critical_selector_v2","algebraic_fiber_v2",
             "critical_value_selector","critical_minimizer_graph","critical_graph_ray",
             "exact_real_decision","exact_event_cells","mais_classify_v3","mais_classify",
             "mais_exact_v3","disappearance_selector","threshold_cells"]]
    paths += ["experiments/"+Path(__file__).name, "experiments/check_m8_3_master.py",
              "results/milestone-8-3-master-theorem.md","results/milestone-8-4-coverage-audit.md",
              "certificates/milestone-8-3-assembly-v1.json","certificates/milestone-8-4-coverage-v1.json",
              "certificates/milestone-8-5-inverse-v1.json","certificates/milestone-8-5-reductions-v1.json"]
    return dict(scope="Synthetic relations and recovery fixtures, six actual axis inputs, M1 root transport only",
                predicate_fixtures=18, axis_inputs=6, synthetic_selections=3, negative_controls=5,
                nine_root_methods=methods, certified_point_chart_indices=owners,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in paths})


if __name__ == "__main__":
    data = run()
    if sys.argv[1:] == ["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as stream:
            json.dump(data,stream,indent=2)
            stream.write("\n")
    ok(data == json.loads(REPORT.read_text(encoding="utf8")), "Selection receipt mismatch")
    print("Verified selection audit controls and M1 transport")
