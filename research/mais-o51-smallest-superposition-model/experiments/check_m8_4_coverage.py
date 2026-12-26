"""M8.4. Derive scalar losses by conditioning, then compare the actual candidate graph."""
import argparse
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "solver"))
from progress_log import emit, stage
import sympy as sp
import critical_minimizer_graph as graph

S, I, L = graph.S, graph.I, graph.lam
sigma, a, t, b, d = graph.X
value = graph.V
q = 1-S
mu, v = q/2, q/3-q**2/4
REPORT = ROOT / "certificates/milestone-8-4-coverage-v1.json"


def require(test, message):
    if not test:
        raise ValueError(message)


def same(lhs, rhs):
    require(sp.cancel(lhs-rhs) == 0, f"Unequal expressions: {lhs} vs {rhs}")


def reject(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise RuntimeError(f"Accepted an invalid claim in {func.__name__}")


def axis_atoms():
    """The computed axis relation must have both weak inequalities."""
    axis = graph.Classification().axis(value, S, I)
    return axis.kind, [(node.kind, [atom.args for atom in node.args]) for node in axis.args]


def check_axis(actual):
    expected = ("or", [("and", [(1-I, ">="), (sp.expand(value-I*v), "=")]),
                       ("and", [(I-1, ">="), (sp.expand(value-v), "=")])])
    require(actual == expected, "Axis equality missing or incorrectly weighted")


def scalar():
    """Integrate directly using the active interval length e. P is a continuous primitive."""
    x, e, s = sp.symbols("x e s")
    dead = q/3
    middle_length = q*((1-e)**3/3 + sp.integrate((1-e+x-a*x)**2, (x, 0, e)))
    same(middle_length, q*(sp.S.One/3-a*e**2+a*(a+1)*e**3/3))
    opt = 2/(1+a)
    same(middle_length-middle_length.subs(e, opt),
         q*a*(a+1)/3*(e-opt)**2*(e+opt/2))
    same(middle_length.subs(e, opt), q*(a-1)**2/(3*(a+1)**2))
    middle = sp.expand(middle_length.subs(e, 1+s/a))
    full = sp.expand(S*s**2 + q*sp.integrate(((1-a)*x-s)**2, (x, 0, 1)))
    same(full, (1-a)**2*v + (s-(1-a)*mu)**2)
    H = {"--": dead, "-+": middle, "++": full}
    P = {"--": dead*(s+a)}
    for left, right, knot in [("--", "-+", -a), ("-+", "++", 0)]:
        same(H[left].subs(s, knot), H[right].subs(s, knot))
        same(H[left].diff(s).subs(s, knot), H[right].diff(s).subs(s, knot))
        integral = sp.integrate(H[right], s)
        P[right] = sp.expand(integral + (P[left]-integral).subs(s, knot))
    for key in H:
        same(P[key].diff(s), H[key])
    return s, H, P


def strata(alpha, sign):
    """t=1. Enumerate all ordered bias knots and all complementary intervals."""
    offsets = [0, alpha, sign, alpha+sign]
    knots = sorted({-x for x in offsets})
    probes = [knots[0]-1, *knots, knots[-1]+1]
    probes += [(l+r)/2 for l, r in zip(knots, knots[1:])]
    for shift in sorted(probes):
        raw = tuple((shift+x > 0) - (shift+x < 0) for x in offsets)
        choices = [("+" if k > 0 else "-") if k else "+-" for k in raw]
        yield raw, tuple("".join(row) for row in product(*choices))


def partition():
    cases, strict, faces = set(), set(), set()
    histogram = Counter()
    counts = Counter()
    for sg, ratio in product((1, -1), (Fraction(1, 2), Fraction(1), Fraction(2))):
        rows = list(strata(ratio, sg))
        cols = list(strata(1/ratio, sg))
        for raw, codes in rows:
            zeros = tuple(j for j, k in enumerate(raw) if not k)
            if zeros:
                faces.add((sg, zeros, codes))
        for (raw, left), (other, right) in product(rows, cols):
            multiplicity = len(left)*len(right)
            histogram[multiplicity] += 1
            counts["strata"] += 1
            counts["incidences"] += multiplicity
            counts["both_outputs_on_seams"] += int(0 in raw and 0 in other)
            for i, j in product(left, right):
                cases.add((sg, i, j))
                if multiplicity == 1:
                    strict.add((sg, i, j))
    require(len(cases) == 72 and len(strict) == 68, "Unexpected code count")
    require(histogram == {1:132, 2:192, 4:88, 8:8, 16:2}, "Boundary strata")
    return cases, faces, dict(counts, strict_pairs=len(strict),
        overlap_histogram={str(k): histogram[k] for k in sorted(histogram)},
        boundary_only=[list(row) for row in sorted(cases-strict)])


def solve_scalar(cases, faces):
    s, H, P = scalar()
    loss = {}
    for sg, code in sorted({(sg, i) for sg, i, _ in cases}):
        lo, hi = code[:2], code[2:]
        # The primitive difference is oriented. The sign remains in the divisor.
        loss[sg, code] = sp.expand(S*H[lo].subs(s, b) +
            q*(P[hi].subs(s, b+sg*t)-P[lo].subs(s, b))/(sg*t))
    tested = 0
    for sg, zeros, codes in sorted(faces):
        offsets = (0, a, sg*t, a+sg*t)
        for code in codes[1:]:
            diff = loss[sg, code]-loss[sg, codes[0]]
            for expr in [diff, *(diff.diff(x) for x in (a, t, b))]:
                residual = expr.subs(b, -offsets[zeros[0]])
                if len(zeros) == 2:
                    residual = residual.subs(a, t)
                same(residual, 0)
            tested += 1
    # Exchange target and nuisance at network level. Swapping features maps a to t²/a.
    for sg, i, j in sorted(cases):
        first = loss[sg, i]
        second = loss[sg, j].xreplace({a: t**2/a, b: d})
        left = first + I*second + 2*L*t**2
        swapped = (loss[sg, j] + I**-1*loss[sg, i].xreplace({a: t**2/a, b: d})
                   + 2*L/I*t**2).xreplace({a: t**2/a, b: d, d: b})
        require(sp.expand(left-I*swapped) == 0, "Incorrect swap")
    return loss, tested


def atoms(sg, left, right, loss):
    """Independent chart oracle. Differentiate the uncleared physical loss."""
    H = (loss[sg, left] + I*loss[sg, right].xreplace({a: t**2/a, b: d})
         + 2*L*t**2)
    D = 12*a**3*t**5
    expected = [(sigma-sg, "="), (a, ">"), (t, ">")]
    for var, factor in [(a, a), (t, t), (b, 1), (d, 1)]:
        expected.append((factor*D*H.diff(var), "="))
    for bias, signal, code in [(b, a, left), (d, t**2/a, right)]:
        for bit, offset in zip(code, [0, signal, sg*t, signal+sg*t]):
            expected.append((a*(bias+offset), ">=" if bit == "+" else "<="))
    expected.append((D*(H-value), "="))
    return expected


def check_atoms(actual, expected):
    require(len(actual) == len(expected) == 16, "Missing test")
    for k, ((x, rel), (y, op)) in enumerate(zip(actual, expected)):
        require(rel == op, f"Wrong relation at atom {k}")
        # Expansion in independent symbols. The expected side must be polynomial.
        polynomial = sp.expand(y)
        require(polynomial.is_polynomial(S, I, L, a, t, b, d, sigma, value), "Denominator")
        require(sp.expand(x-polynomial) == 0, f"Wrong polynomial at atom {k}")


def check_index(keys, cases):
    require(len(keys) == len(cases) and set(keys) == cases, "Wrong system index")


def controls(cases):
    reject(same, (1-S)/3, v)
    reject(same, 2*L*t**2, I*(2*L*t**2))
    reject(check_axis, ("or", axis_atoms()[1][:1]))
    reject(check_index, list(cases)[:-1], cases)
    reject(check_index, list(cases)+[next(iter(cases))], cases)
    reject(check_index, [c for c in cases if c != (1, "--++", "--++")], cases)
    # Matching the value at a zero corner does not suffice for stationarity.
    reject(same, (b+a).diff(b).subs(b, -a), 0)
    # Fixtures are independent of the table generator. Exercise missing/changed atoms.
    base = atoms(1, "----", "----", {(1, "----"): q/3})
    reject(check_atoms, base[:-1], base)
    for k, item in [(1, (a, ">=")), (3, (a, "=")), (7, (a*b, "<")),
                    (11, (-a*d, "<=")), (15, (base[15][0]/2, "="))]:
        wrong = base.copy()
        wrong[k] = item
        reject(check_atoms, wrong, base)
    return 13


def sources():
    paths = ["PROBLEM.md", "results/milestone-8-3-master-theorem.md",
             "results/scalar-reduction-theorems.md", "experiments/algebraic_candidates.py",
             "solver/critical_minimizer_graph.py", "solver/exact_event_cells.py",
             "solver/run_instrumented.py", "solver/progress_log.py",
             "certificates/completeness-model-correspondence-v1.json"]
    audit = json.loads((ROOT/"certificates/milestone-7-export-audit-v1.json").read_text(encoding="utf8"))
    master = json.loads((ROOT/"certificates/milestone-8-3-assembly-v1.json").read_text(encoding="utf8"))
    pins = {**audit["files"], **master["source_sha256"]}
    hashes = {f: hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in paths}
    for f in paths:
        require(pins.get(f) == hashes[f], "Source changed: "+f)
    hashes[Path(__file__).resolve().relative_to(ROOT).as_posix()] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    return hashes


def preflight():
    with stage("cases-and-adverse-tests"):
        hashes = sources()
        cases, faces, counts = partition()
        counts["negative_controls"] = controls(cases)
        check_axis(axis_atoms())
        keys = list(graph.all_codes())
        check_index(keys, cases)
    with stage("conditional-residual-and-seams"):
        loss, comparisons = solve_scalar(cases, faces)
        counts.update(loss_extensions=len(loss), scalar_faces=len(faces),
                      first_jet_comparisons=comparisons, swap_identities=len(cases))
        emit("scalar-pass", **counts)
        print(json.dumps(counts), flush=True)
    return keys, loss, counts, hashes


def run(preflight_only):
    keys, loss, counts, hashes = preflight()
    if preflight_only:
        return
    with stage("construct-production-relation", total=len(keys)):
        actual = graph.Classification().candidate(graph.X, value, S, I, L)
        require(actual.kind == "or" and len(actual.args) == len(keys), "Candidate union")
    with stage("independent-polynomial-comparison", total=len(keys)):
        for number, (case, clause) in enumerate(zip(keys, actual.args), 1):
            emit("chart-start", completed=number-1, total=len(keys), chart=case)
            require(clause.kind == "and" and all(x.kind == "atom" for x in clause.args),
                    "Unexpected clause")
            check_atoms([x.args for x in clause.args], atoms(*case, loss))
            emit("chart-pass", completed=number, total=len(keys), chart=case)
            if number % 6 == 0:
                print(json.dumps({"charts_verified": number, "total": len(keys)}), flush=True)
    counts.update(charts=len(keys), atoms=16*len(keys))
    return dict(scope="Candidate coverage and chart identities only", counts=counts,
                source_sha256=hashes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--preflight", action="store_true")
    mode.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    result = run(args.preflight)
    if result is not None:
        if args.write_new:
            with REPORT.open("x", encoding="utf8", newline="\n") as stream:
                json.dump(result, stream, indent=2)
                stream.write("\n")
        require(result == json.loads(REPORT.read_text(encoding="utf8")), "Receipt mismatch")
        print("Verified M8.4 candidate coverage and chart identities.")
