"""Validate the final MAIS-O51 statement, evidence bindings and exact examples."""
import argparse
from fractions import Fraction as Q
import json
from math import prod
import re
from pathlib import Path

import sympy as sp

import replay_m8_assembly as replay
from progress_log import emit, stage
import check_m8_1_objective as original
import check_m8_3_master as master
from check_m8_9_fixed import cert, match, reject

ROOT = replay.ROOT
PAPER = ROOT / "results/milestone-8-10-master-theorem.md"
REPORT = ROOT / "certificates/milestone-8-10-assembly-v1.json"


def relative(path):
    return path.relative_to(ROOT).as_posix()


def references(text, frozen):
    expected = frozen["sha256"].copy()
    historical = cert("established-case-reconciliation-v1")["evidence_sha256"]
    expected["certificates/exact-tie-three-fifths.json"] = historical[
        "certificates/exact-tie-three-fifths.json"]
    for path in (replay.SNAPSHOT, Path(__file__).resolve()):
        expected[relative(path)] = replay.digest(path)
    links = {}
    for ref in re.findall(r"\]\(([^)]+)\)", text):
        path = (PAPER.parent / ref).resolve()
        match(path.is_relative_to(ROOT) and path.is_file(), True, "Missing or external " + ref)
        name = relative(path)
        if name not in links:
            links[name] = replay.digest(path)
            match(links[name], expected.get(name), "Unbound " + name)
    match([p for p in links if "milestone-8-7-escape-" in p],
          ["certificates/milestone-8-7-escape-v2.json"], "Wrong escape version")
    return dict(sorted(links.items()))


def span(text, start, end):
    match(text.count(start), 1, start)
    i = text.index(start)
    return text[i:text.index(end, i)]


def statement(text, prior):
    # Compare each retained mathematical block, allowing only the listed edits.
    blocks = [
        ("## Theorem", "The number of physical quadruples"),
        (r"\#W(p)=", r"\le"),
        ("| Positive penalty |", "the importance cutoff for participation."),
        ("**IV. Phase diagram.", "See the [source reconciliation]"),
        ("## 2. Make the candidate", "The [symbolic comparison]"),
        ("## 3. Select the value", "**Why the count is finite."),
        ("## 4. Locate disappearance", "This proves III"),
        ("**Participation.**", "A projection cut alone"),
        ("## 6. Finite exact", "The [projection hypotheses"),
        ("4. **Read the answer.", "There are finitely many variables"),
        ("## 7. Worked outputs", "## 8. Source map"),
    ]
    for start, end in blocks:
        kept = span(prior, start, end).strip()
        kept = kept.replace("4592 off-axis", "640 off-axis")
        kept = kept.replace("The [assembly check]", "The [8.3 point check]")
        kept = kept.replace("The squared prediction moment", "In this section $M$ denotes a moment.\n"
                            "The squared prediction moment")
        match(text.count(kept), 1, "Changed audited block " + start)
    for token in [r"\le1284 .", r"$n(p)\le640$", r"$C=\lambda_c(S,I)\in[0,A)$",
                  r"$C(S,I)=M C(S,j)$", r"$C(S,j)\le(j-q)v/2$",
                  r"2\ell<jv(2/a-t^2/a^2-1)-q(1-\delta)v",
                  r"$0\le C(S,I)<A$", r"n\le300+2(120+50)=640",
                  "all leading sums", "first nonzero pivot", "Whole parameter space.",
                  "Only escape v2 is accepted.", "unrestricted anchor benchmark remains unrun"]:
        match(token in text, True, "Missing " + token)
    for stale in ("9184", "4592", "escape-v1.json", "Still to audit"):
        match(stale in text, False, "Stale draft statement")
    match(re.findall(r"^## (\d+)\.", text, re.M), list("12345678"), "Section order")
    rows = master.crosswalk(text, cert("milestone-8-2-dependencies-v1"))
    match(rows, cert("milestone-8-3-assembly-v1")["crosswalk"], "Task and rule map")
    return dict(retained_blocks=len(blocks), tasks=3, rules=7, signed_chart_pairs=2*6**2)


def degrees(text):
    rows = [line.strip("|").split("|") for line in text.splitlines()
            if line.startswith(("| Common |", "| Mixed |", "| Affine |"))]
    saved = cert("milestone-8-7-count-v1")
    totals = []
    for row, chart, name in zip(rows, saved["charts"], ("Common", "Mixed", "Affine"), strict=True):
        label, _, values, lifts, assignments, total = map(str.strip, row)
        ds = [int(x) for x in values.split(",")]
        match([label, ds, int(lifts), int(assignments)],
              [name, chart["degrees"], chart["lifts"], chart["assignments"]], name)
        per, remainder = divmod(prod(ds), int(lifts))
        match((per, remainder), (chart["per_assignment"], 0), "Lifts")
        match(int(total), per*int(assignments), "Assignments")
        totals.append(int(total))
    n = sum(totals)
    match(n, saved["off_axis_orbits"], "Off-axis count")
    # The two possible axis orbits occur only at I=1 and m=A.
    for importance in (Q(1, 5), Q(1), Q(5)):
        for axes in (False, True):
            a = int(axes and importance <= 1) + int(axes and importance >= 1)
            for k in range(n+1):
                master.count(importance, axes, k, 2*(k+a))
    match(2*(n+2), saved["physical_bound"], "Physical count")
    return dict(contributions=totals, orbit_bound=n, physical_bound=2*(n+2))


def comparison(text):
    # Check the limiting-axis estimate directly before taking the limits.
    a, t, j, q, delta, ell, v = sp.symbols("a t j q delta ell v")
    lower = q*(1-delta)*t**2*v + j*v*((1-t**2/a)**2+t**2) + 2*ell*t**2
    rhs = j*v*(2/a-t**2/a**2-1)-q*(1-delta)*v
    match(sp.cancel((j*v-lower)/t**2 - (rhs-2*ell)), 0, "Axis-limit reduction")
    match(sp.expand(rhs.subs({a: 1, t: 0, delta: 0})-(j-q)*v), 0, "Axis limit")
    # Evaluate the anchor witness from the raw distribution, without the chart library.
    w = cert("milestone-8-6-boundary-v1")["witness"]
    S, I, penalty = map(Q, (w["S"], w["I"], w["penalty"]))
    point = list(map(Q, w["weights"]+w["biases"]))
    axis = I*((1-S)/3-(1-S)**2/4)
    gap = axis-original.original(S, I, penalty, *point)
    match(gap, Q(w["margin"]), "Witness value")
    match(0 < Q(w["axis_limit_bound"]) < penalty and gap > 0, True, "Jump witness")
    match("A-J_{1/40}="+str(gap) in text, True, "Margin in document")
    # Independently interpolate the one-output integral using exact piecewise quadrature.
    # At fixed scale 1/2, the clipped triangular integral has degree at most four in h.
    h = sp.Symbol("h")
    def single(u):
        def conditional(y):
            return original.average(Q(1, 2), lambda x: (x-max(Q(0), x-y+u)/2)**2, [y-u])
        return original.average(Q(1, 2), conditional, [u, 1+u])
    values = [(Q(k, 8), single(Q(k, 8))) for k in range(1, 6)]
    if not all(isinstance(f, Q) for _, f in values):
        raise ArithmeticError("Inexact quadrature")
    poly = sp.expand(sp.interpolate(values, h))
    if poly.has(sp.Float):
        raise ArithmeticError("Inexact interpolation")
    formula, = re.findall(r"^F\(h\)=([0-9h^/+\-]+)\s*\.", text, re.M)
    displayed = sp.sympify(re.sub(r"(\d)h", r"\1*h", formula.replace("^", "**")), locals={"h": h})
    match(sp.expand(poly-displayed), 0, "Trial polynomial")
    trial = cert("milestone-8-9-rays-v1")["trials"]
    u = Q(7, 16)
    loss = single(u)
    slope = Q(poly.diff(h).subs(h, u))
    level = 2*(Q(5, 48)-2*loss)
    match((str(loss), str(slope), str(level)),
          (trial["loss"], trial["derivative"], trial["unit_lower"]), "Trial witness")
    match(slope < 0 and level > Q(1291, 90112), True, "Strict separation")
    for token in ["F="+str(loss), "F'="+str(slope), "C(1/2,1)>"+str(level)+">1291/90112"]:
        match(token in text, True, "Trial formula " + token)
    return dict(anchor_margin=str(gap), trial_loss=str(loss), slope=str(slope),
                strict_lower=str(level))


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    with stage("frozen-inputs"):
        frozen = replay.check_inputs()
        text = PAPER.read_text(encoding="utf8")
        old = master.PAPER.read_text(encoding="utf8")
    with stage("adverse-statements"):
        mutations = [
            (statement, r"+2\lambda w_1^2w_2^2", r"+\lambda w_1^2w_2^2", old),
            (statement, r"u\le A,", "u<A,", old),
            (statement, r"h<u]", r"h\le u]", old),
            (statement, "----", "++++", old),
            (statement, r"\in[0,A)", r"\in[0,A]", old),
            (statement, r"$C(S,j)\le(j-q)v/2$", r"$C(S,j)\le jv/2$", old),
            (statement, "640 off-axis", "641 off-axis", old),
            (statement, r"\le1284 .", r"\le1282 .", old),
            (statement, "Rule 7 ·", "Removed ·", old),
            (statement, r"\forall\varepsilon>0\ \exists\ell", r"\exists\varepsilon>0\ \exists\ell", old),
            (degrees, "| 2 | 1 | 300 |", "| 2 | 2 | 600 |"),
            (degrees, "| 4 | 2 | 240 |", "| 2 | 2 | 480 |"),
            (comparison, "-h^4/64", "+h^4/64"),
            (comparison, ">18017/1048576", ">18018/1048576"),
            (references, "escape-v2.json", "escape-v1.json", frozen),
            (references, "../PROBLEM.md", "../../PROBLEM.md", frozen),
        ]
        for k, (fn, before, after, *extra) in enumerate(mutations, 1):
            match(before in text, True, before)
            reject(fn, text.replace(before, after, 1), *extra)
            emit("rejected", completed=k, total=len(mutations))
    with stage("statement-and-direct-links"):
        bindings = references(text, frozen)
        mapping = statement(text, old)
        count = degrees(text)
    with stage("point-and-boundaries"):
        master.scalar_branches()
        point = master.point(*master.polynomials(text))
        match(point, cert("milestone-8-3-assembly-v1")["symmetric_point"], "Root transport")
        master.boundaries()
        witnesses = comparison(text)
    sources = {relative(p): replay.digest(p) for p in (PAPER, replay.SNAPSHOT, Path(__file__).resolve())}
    return dict(scope="Statement, direct links, inherited source bindings and exact witnesses",
                negative_controls=len(mutations), frozen_files=len(frozen["sha256"]),
                prior_receipts=len(frozen["receipts"]), statement=mapping, counts=count,
                symmetric_point=point, comparisons=witnesses, direct_links=bindings,
                source_sha256=sources)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    data = verify()
    if args.write_new:
        with REPORT.open("x", encoding="utf8", newline="\n") as output:
            json.dump(data, output, indent=2)
            output.write("\n")
    match(data, json.loads(REPORT.read_bytes()), "Assembly receipt changed")
    print(f"Verified 3 tasks, 7 rules, {len(data['direct_links'])} direct references, "
          f"{data['negative_controls']} false claims rejected.")
