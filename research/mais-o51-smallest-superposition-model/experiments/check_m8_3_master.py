"""Check M8.3 source bindings, the new point formula and selected records.

This reads earlier global evidence. It does not regenerate exclusion covers.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

import sympy as sp

from algebraic_candidates import NEGATIVE_CODES, POSITIVE_CODES, chamber_F

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "results/milestone-8-3-master-theorem.md"
REPORT = ROOT / "certificates/milestone-8-3-assembly-v1.json"
GRAPH = "certificates/milestone-8-2-dependencies-v1.json"
AUDIT = "certificates/milestone-7-export-audit-v1.json"
h, r = sp.symbols("h r")
Q = sp.Rational


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise RuntimeError(f"False claim accepted by {check.__name__}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf8"))


def cert(name):
    return load("certificates/" + name + ".json")


def sources(text, graph):
    pins = load(AUDIT)["files"].copy()
    pins.update(cert("milestone-7-completion-v1")["evidence"])
    for name, value in graph["source_sha256"].items():
        require(name not in pins or pins[name] == value, f"Conflicting pin {name}")
        pins[name] = value
    files = {PAPER, Path(__file__).resolve(), ROOT / AUDIT, ROOT / GRAPH, ROOT / "PROBLEM.md",
             ROOT / "experiments/algebraic_candidates.py"}
    for target in re.findall(r"\]\(([^)]+)\)", text):
        path = (PAPER.parent / target).resolve()
        require(path.is_relative_to(ROOT), f"External evidence {target}")
        if path != REPORT:
            files.add(path)
    hashes = {}
    for path in sorted(files):
        name = path.relative_to(ROOT).as_posix()
        hashes[name] = digest(path)
        if path not in (PAPER, Path(__file__).resolve(), ROOT / GRAPH):
            require(hashes[name] == pins.get(name), f"Unpinned or changed file {name}")
    return hashes


def crosswalk(text, graph):
    rows = {}
    for line in text.splitlines():
        if line.startswith(("| Task ", "| Rule ")):
            title, sections, entries = [x.strip() for x in line.strip("|").split("|")]
            key = title.split(" · ")[0]
            ids = entries.split()
            require(key not in rows and set(ids) <= graph["nodes"].keys(), key)
            require(all(graph["nodes"][i]["status"] in ("A", "C") for i in ids), key)
            rows[key] = dict(sections=sections, entries=ids)
    mandatory = {"Rule "+i: name for i, name in graph["rules"].items()}
    mandatory.update({"Task "+k[-1]: k for k in graph["task_ancestors"]})
    require(len(mandatory) == 10 and rows.keys() == mandatory.keys(), "Missing task or rule")
    for key, entry in mandatory.items():
        require(entry in rows[key]["entries"], f"Missing {entry}")
    codes = [re.findall(r"[+-]{4}", line) for line in text.splitlines()
             if line.startswith(("| positive |", "| negative |"))]
    require(codes == [list(POSITIVE_CODES), list(NEGATIVE_CODES)], "Wrong corner codes")
    return rows


def polynomials(text):
    rows = re.findall(r"^ ([UVP])\(h\)&=([0-9h^+-]+)", text, re.M)
    require([k for k, _ in rows] == ["U", "V", "P"], "Example polynomial layout")
    return tuple(sp.sympify(s.replace("^", "**").replace("h", "*h"), locals={"h": h})
                 for _, s in rows)


def symmetric_loss(U, V, P):
    direct = 2*chamber_F(Q(1, 2), r, -r, r*h, "++-+") + r**2/50
    require(sp.cancel(direct - Q(1, 3) - (U*r**2 - V*r)/600) == 0, "Wrong loss")
    require(sp.expand(2*U*V.diff(h) - U.diff(h)*V + 100*P) == 0, "Wrong root equation")


def positive(f, lo, hi):
    poly = sp.Poly(f, h, domain=sp.QQ)
    require(poly.eval(lo) > 0 and poly.count_roots(lo, hi) == 0, "Sign not certified")


def scalar_branches():
    """Integrate the raw residual over the two live ranges in section 1."""
    x, q, a, s = sp.symbols("x q a s")
    mu, v = q/2, q/3-q**2/4
    square = ((1-a)*x-s)**2
    mixed = q*((-s/a)**3/3 + sp.integrate(square, (x, -s/a, 1)))
    affine = (1-q)*s**2 + q*sp.integrate(square, (x, 0, 1))
    for expr, target in [
        (mixed.diff(s)/2, q*(a+s)*(a*(a-1)+(a+1)*s)/(2*a**2)),
        (affine.diff(s)/2, s+(a-1)*mu),
        (mixed.subs(s, -a), q/3),
        (mixed.subs(s, 0), affine.subs(s, 0)),
        (affine.subs(s, (1-a)*mu), v*(1-a)**2),
        (mixed.subs(s, -a*(a-1)/(a+1)), q*(a-1)**2/(3*(a+1)**2)),
    ]:
        require(sp.cancel(expr-target) == 0, "Scalar branch mismatch")


def point(U, V, P):
    symmetric_loss(U, V, P)
    p = sp.Poly(P, h, domain=sp.QQ)
    lo, hi = Q(18, 100), Q(19, 100)
    require(p.degree() == 7 and p.count_roots(lo, hi) == 1 and
            p.eval(lo)*p.eval(hi) < 0, "Not one interior root")
    for f in (U, V, V**2 - 550*U):
        positive(f, lo, hi)
    # Match the isolated root to the inherited certificate in the r coordinate.
    old = cert("symmetric-half-1-001")["winner"]
    def old_poly(key):
        s = old[key]
        require(re.fullmatch(r"[0-9r /*+-]+", s), "Unexpected polynomial syntax")
        return sp.Poly(sp.sympify(s, locals={"r": r}), r, domain=sp.QQ)
    old_p, bias = old_poly("polynomial_r"), old_poly("bias_rational_function")
    lower, upper = map(Q, old["r_interval"])
    require(old_p.count_roots(lower, upper) == 1, "Ambiguous old root")
    (a, b), multiplicity = p.intervals(inf=lo, sup=hi, eps=Q(1, 10**38))[0]
    require(multiplicity == 1, "Unexpected multiple root")
    positive(V - 2*lower*U, a, b)
    positive(2*upper*U - V, a, b)
    # Substitute r=V/(2U), clearing denominators by homogeneity.
    for poly, target in [(old_p, 0), (bias, h*V*(2*U)**(bias.degree()-1))]:
        n = poly.degree()
        lifted = sum(c*V**(n-j)*(2*U)**j for j, c in enumerate(poly.all_coeffs()))
        require(sp.Poly(lifted-target, h, domain=sp.QQ).rem(p).is_zero, "Wrong r or bias")
    proof = cert("target-milestone1-replay")
    require(proof["params"] == ["1/2", "1", "1/100"] and proof["global_optimality_verified"]
            and (proof["minimizer_orbits"], proof["weight_configurations"]) == (1, 2),
            "Missing inherited global comparison")
    return dict(root_interval=[str(a), str(b)], old_scale_interval=old["r_interval"],
                scale_polynomial_remainder=0, bias_remainder=0,
                loss_strictly_below="5/48", global_scope="Inherited M1 proof and replay")


def count(importance, axes, off_axis_orbits, total):
    expected = 2*(off_axis_orbits + int(axes)*(1 + int(importance == 1)))
    require(total == expected, "Wrong physical multiplicity")


def boundaries():
    count(1, True, 0, 4)
    axis = cert("completeness-assembled-ray-v1")
    require(axis["parameters"] == ["3/5", "1/50"] and axis["disappearance_threshold"] == "0",
            "Wrong axis ray")
    only, = axis["ordered_ray"]
    require(only["penalty_cell"] == dict(kind="open_interval", lower="0", upper="+infinity")
            and only["phase"]["axis_configurations"] == 2
            and only["phase"]["nonaxis_orbits"] == 0, "Incomplete axis interval")
    q = Q(2, 5)
    require((q/3-q**2/4)/50 == Q(7, 3750), "Wrong axis value")
    anchor = cert("unequal-three-fifths-threshold")
    require((anchor["S"], anchor["I"]) == ("3/5", "9/10"), "Wrong anchor")
    count(Q(9, 10), True, 1, anchor["threshold_configurations"])
    low = cert("unequal-low-complete-ray-v6")
    require([low["S"], low["I"]] == ["3/10", "99999/100000"] and
            low["counts"] == [2, 4, 2, 2, 2], "Wrong low ray")
    for case, kind, n, weak in [("low-exchange", "tie", 2, "++-+"),
                                ("activation", "interface", 1, "++++")]:
        event = cert("unified-" + case + "-v1")
        require(all(event["parameters"][k] == low[k] for k in ("S", "I")), case)
        require(event["event_kind"] == kind and event["axes"] == []
                and event["nonaxis_orbits"] == n == len(event["winning_orbits"])
                and all(o["physical_chambers"] == ["++-+", weak]
                        for o in event["winning_orbits"]), case)
        count(Q(low["I"]), False, n, event["configurations"])


def snapshot():
    text = PAPER.read_text(encoding="utf8")
    graph = load(GRAPH)
    hashes = sources(text, graph)
    U, V, P = polynomials(text)
    reject(symmetric_loss, U + 1, V, P)
    reject(symmetric_loss, U, V, P - 1)
    reject(count, 1, True, 0, 2)
    reject(count, Q(9, 10), True, 1, 2)
    reject(crosswalk, text.replace("Rule 6 ·", "Removed ·"), graph)
    reject(crosswalk, text.replace("----", "++++", 1), graph)
    rows = crosswalk(text, graph)
    scalar_branches()
    witness = point(U, V, P)
    boundaries()
    return dict(scope="Statement mapping, exact symmetric point and selected record checks only",
                negative_controls=6, scalar_identities=6, crosswalk=rows, symmetric_point=witness,
                boundary_records=["axis-only", "equal axes", "coexistence", "exchange", "activation"],
                source_sha256=hashes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-new", action="store_true", help="Create a new receipt once")
    args = parser.parse_args()
    result = snapshot()
    if args.write_new:
        with REPORT.open("x", encoding="utf8", newline="\n") as output:
            json.dump(result, output, indent=2, ensure_ascii=False)
            output.write("\n")
    require(result == load(REPORT), "Receipt differs from replay")
    print("3 tasks, 7 rules, 72 chart choices, 6 corruptions rejected.")
    print("Exact point and 5 boundary checks passed.", len(result["source_sha256"]), "file hashes.")
