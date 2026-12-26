"""Compare the established rays, duals and a better trial against the audited bounds."""
import json
import sympy as sp
from check_m8_9_fixed import ROOT, Q, cert, count, emit, match, pins, reject, run, stage
import check_certified_low_ray_output as low
from disappearance_selector import real_input
from threshold_cells import rational as R
from unified_loss import chamber_loss


def bounds(s, j):
    q = 1-s
    v = q/3-q*q/4
    return (j-q)*v/2, j*v


def strict(c, axis):
    match(0 <= c < axis, True, "Strict threshold bound")


def anchor():
    rec = cert("unequal-three-fifths-ray-replay")
    leaves = rec["panel_exclusion_leaves"]
    match((len(leaves), sum(leaves)), (27, rec["total_exclusion_leaves"]), "Panel cover")
    s, j = Q(3, 5), Q(9, 10)
    proof = cert("unequal-three-fifths-threshold")
    for obj in (rec, proof):
        match((Q(obj["S"]), Q(obj["I"])), (s, j), "Anchor parameters")
    x, y = map(Q, proof["enclosure"])
    w = cert("milestone-8-6-boundary-v1")["witness"]
    lim, axis = bounds(s, j)
    u, v = map(Q, w["weights"])
    f, g = map(Q, w["losses"])
    ell = Q(w["penalty"])
    match(axis-f-j*g-2*ell*(u*v)**2, Q(w["margin"]), "Subaxis witness")
    match(Q(w["margin"]) > 0 and Q(w["axis_limit_bound"]) == lim < ell < x < y, True, "Jump")
    match(y-x, Q(1, 10**24), "Enclosure width")
    cuts = cert("milestone-8-6-threshold-v1")["positive_enclosures"]
    for scale in (1, 1/j):
        match(list(map(Q, cuts[str(j*scale**2)])), [scale*x, scale*y], "Dual cut")
        strict(scale*y, scale*axis)
    count(j, True, 1, proof["threshold_configurations"])
    return dict(panels=len(leaves), leaves=sum(leaves), axis_limit=str(lim),
                penalty=str(ell), cuts=cuts, counts=[2, 4, 2])


def low_ray():
    path = ROOT / "certificates/certified-low-ray-output-v2.json"
    match(json.loads(json.dumps(low.verify(path))), cert("certified-low-ray-output-check-v1"),
          "Low-ray root and label replay")
    rec = json.loads(path.read_bytes())
    s, j = Q(3, 10), Q(99999, 100000)
    match(rec["parameters"], dict(S=str(s), I=str(j)), "Low parameters")
    dual = low.dual(rec)
    match(dual["normalization"], dict(root_parameter_I=str(j), swap_features=True,
          physical_penalty_multiplier=str(1/j), physical_value_multiplier=str(1/j)), "Dual scales")
    last = Q(0)
    for label in "TAC":
        event = rec["events"][label]
        lo, hi = map(Q, event["box"][event["parameter_coordinate"]])
        match(last < lo < hi, True, "Event order")
        last = hi
    lim, axis = bounds(s, j)
    match(last < lim < axis, True, "Continuous endpoint")
    winners = [["high"], ["high", "low"], ["low"], ["affine"], ["affine"], ["axis"], ["axis"]]
    counts = []
    for cell, expected in zip(rec["ordered_cells"], winners, strict=True):
        match(cell["winners"], expected, "Boundary winner")
        axes = expected == ["axis"]
        total = cell["configurations"]
        count(j, axes, 0 if axes else len(expected), total)
        counts.append(total)
    return dict(counts=counts, axis_limit=str(lim), dual_multiplier=str(1/j),
                order=["exchange", "activation", "continuous disappearance"])


def sparse():
    x, y = cert("participating-sparse-output-v1")["results"]
    q = Q(cert("unequal-sparse-all-rays-v1")["q_upper"])
    match(q, Q(1, 2**60), "Sparse range")
    for row, scale in [(x, 1), (y, 1/q)]:
        match(list(map(Q, row["parameters"])), [1-q, q*scale**2, q*q*scale/10], "Sparse point")
        match((row["axes"], row["nonaxis_orbits"], Q(row["contraction_ratio"]) < 1),
              ([], 1, True), "Sparse winner")
        count(q*scale**2, False, 1, row["configurations"])
    match(x["shape_root"], y["shape_root"], "Sparse root")
    a, = x["winning_orbits"]
    b, = y["winning_orbits"]
    for key in ("squared_weights", "biases", "physical_chambers"):
        match(a[key], b[key][::-1], "Sparse swap")
    match((a["strong_feature"], b["strong_feature"]), (1, 2), "Sparse orientation")
    # The encoded numerators agree, the second denominator is q times the first.
    m, n = x["minimum_loss"], y["minimum_loss"]
    match(m["numerator"], n["numerator"], "Sparse numerator")
    den = m["denominator"]
    match(den["variables"], n["denominator"]["variables"], "Sparse variables")
    match([[power, str(q*Q(coef))] for power, coef in den["terms"]],
          n["denominator"]["terms"], "Sparse denominator")
    return dict(parameters=[x["parameters"], y["parameters"]], multiplier=str(1/q))


def edge_cases():
    rec = cert("completeness-assembled-ray-v1")
    row, = rec["ordered_ray"]
    match((rec["parameters"], rec["disappearance_threshold"]), (["3/5", "1/50"], "0"), "Axis ray")
    match((len(row["events"]), any(row["events"].values())), (20, False), "Axis events")
    count("1/50", True, row["phase"]["nonaxis_orbits"], row["phase"]["configurations"])
    seam = cert("milestone-8-7-seam-v1")
    match((seam["nullity"], sum(seam["leaves"].values())), (1, 2829), "Singular seam")
    match((seam["orbits"], seam["configurations"]), (1, 2), "Singular count")
    return dict(axis_events=0, singular_nullity=1, singular_configurations=2)


def trials():
    # Under the atom/uniform mixture, integrate the clipped triangle independently.
    x, y, h = sp.symbols("x y h")
    error = (x-(x-y+h)/2)**2
    atom = error.subs({x: 0, y: 0})
    xonly = sp.integrate(error.subs(y, 0), (x, 0, 1))
    yonly = sp.integrate(error.subs(x, 0), (y, 0, h))
    both = sp.integrate(sp.integrate(error, (y, 0, x+h))+x*x*(1-x-h), (x, 0, 1-h))
    both += sp.integrate(sp.integrate(error, (y, 0, 1)), (x, 1-h, 1))
    F = sp.expand((atom+xonly+yonly+both)/4)
    half = sp.Rational(1, 2)
    match(sp.cancel(F-chamber_loss(half, half, -half, h/2, "++-+")), 0, "Triangle")
    H = sp.Rational(7, 16)
    loss = F.subs(h, H)
    slope = sp.diff(F, h).subs(h, H)
    match(loss, sp.Rational(601309, 12582912), "Trial loss")
    match(bool(slope != 0), True, "Strict improvement by varying h")
    rec = cert("milestone-8-8-rays-v1")
    args = ["1/2", "9/10", "10/9", "1", "[[10,0,-9],2]", "[[9,0,-10],2]"]
    match([row["importance"] for row in rec["rays"]], args, "Restricted inputs")
    for k, row in enumerate(rec["rays"]):
        i = real_input(row["importance"])[1]
        c = real_input(row["cut"])[1]
        L = R(2)*(min(i, R(1))*R(sp.Rational(5, 48))-(R(1)+i)*R(loss))
        if k == 0:
            match(L < R(0) and c == R(0), True, "Zero restricted endpoint")
        else:
            match(R(0) < c < L, True, "Restricted cut mistaken for global")
        if row["importance"] == "1":
            match(L == R(sp.Rational(18017, 1048576)), True, "Unit importance")
        emit("trial", completed=k+1, total=len(args))
    return dict(F=str(F), loss=str(loss), derivative=str(slope), unit_lower="18017/1048576",
                strict_separations=args[1:], inconclusive=args[0])


def verify():
    reject(strict, Q(5, 48), Q(5, 48))
    reject(strict, -1, 2)
    reject(count, "99999/100000", False, 1, 4)
    reject(count, "99999/100000", True, 0, 4)
    names = ["unequal-three-fifths-ray-replay", "unequal-three-fifths-threshold",
             "milestone-8-6-threshold-v1", "milestone-8-6-boundary-v1",
             "certified-low-ray-output-v2", "certified-low-ray-output-check-v1",
             "participating-sparse-output-v1", "unequal-sparse-all-rays-v1",
             "completeness-assembled-ray-v1", "milestone-8-7-seam-v1", "milestone-8-8-rays-v1",
             "milestone-8-9-fixed-v1"]
    data = dict(scope="Boundary, dual and trial comparisons with inherited global covers",
                negative_controls=4, source_sha256=pins(names, ["experiments/check_m8_9_rays.py",
                "experiments/check_m8_9_fixed.py", "experiments/check_certified_low_ray_output.py",
                "solver/certified_low_ray_v2.py", "algebraic/unified_loss.py"]))
    for i, fn in enumerate((trials, anchor, low_ray, sparse, edge_cases)):
        with stage(fn.__name__):
            data[fn.__name__] = fn()
            emit("ray-comparison", completed=i+1, total=5)
    return data


if __name__ == "__main__":
    run("rays", verify)
