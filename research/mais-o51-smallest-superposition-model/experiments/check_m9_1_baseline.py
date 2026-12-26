"""Check the two Lean transcripts, declaration inventory and proof obligations."""
import argparse
from collections import Counter
from graphlib import TopologicalSorter, CycleError
import json
from pathlib import Path
import re
import sys

from run_m9_1_lean import LAKE, ROOT, SOURCE, instrument, inventory, sha
from progress_log import stage, emit
from check_m9_1_links import comparisons

PAPER = ROOT / "formal/milestone-9-1-baseline.md"
REPORT = ROOT / "certificates/milestone-9-1-lean-v2.json"
HISTORY = ROOT / "results/review-lean-output.txt"
MASTER = ROOT / "results/milestone-8-10-master-theorem.md"
GRAPH = ROOT / "certificates/milestone-8-2-dependencies-v1.json"
ASSEMBLY = ROOT / "certificates/milestone-8-10-assembly-v1.json"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def read(p):
    return p.read_text(encoding="utf8")


def data(p):
    return json.loads(p.read_bytes())


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("Accepted false claim: " + fn.__name__)


def clean(text):
    require(not re.search(r"\b(sorry|admit|sorryAx|axiom|axioms?\s*:|unsafe|native_decide)\b",
                          text), "Unexpected escape or axiom declaration")


def qualified(kind, name):
    return ("_private.MaisO51.0." if kind == "private theorem" else "") + "MaisO51." + name


def axioms(lines, expected):
    results = {}
    for line in lines:
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        require(m is not None, "Unexpected Lean output: " + line)
        name, items = m.groups()
        require(name not in results, "Duplicate " + name)
        results[name] = items.split(", ")
        require(results[name] == ALLOWED, "Unexpected axioms: " + name)
    require(list(results) == expected, "Missing, reordered or unexpected declarations")
    return results


def acyclic(graph):
    require(all(set(v) <= graph.keys() for v in graph.values()), "Missing dependency")
    try:
        return list(TopologicalSorter(graph).static_order())
    except CycleError as err:
        raise ValueError("Cyclic proof dependency") from err


def scan(lean, report):
    clean(lean)
    decls = inventory(lean)
    require(Counter(k for k, _ in decls) ==
            {"theorem": 23, "private theorem": 2, "noncomputable def": 3}, "Inventory")
    headers = {}
    for m in re.finditer(r"^(?:private )?theorem (\w+).*? := by", lean, re.M | re.S):
        headers[m[1]] = " ".join(m[0].split()).removesuffix(" := by")
    for m in re.finditer(r"^noncomputable def (\w+) .*?$", lean, re.M):
        headers[m[1]] = m[0]
    names = [n for _, n in decls]
    entries = re.findall(r"^\| (\w+) \| (9\.\d+) \| (.+) \|$", report, re.M)
    require([n for n, _, _ in entries] == names and set(names) == headers.keys(), "Coverage")
    table = {}
    for (kind, name), (_, step, meaning) in zip(decls, entries, strict=True):
        line = lean[:lean.index(kind + " " + name + " ")].count("\n")+1
        table[qualified(kind, name)] = dict(kind=kind, line=line, statement=headers[name],
                                           proposed_reuse=step, correspondence=meaning, uses=[])
    return table, headers


def builds(logs, lean, table):
    env = data(logs / "environment.json")
    require(data(logs / "completion.json")["exit_code"] == 0, "Lake failed")
    require(env["source_sha256"] == sha(SOURCE), "Changed Lean source")
    require(env["lean"].startswith("Lean (version 4.19.0,"), "Compiler version")
    require(read(LAKE / "lean-toolchain").strip() == "leanprover/lean4:v4.19.0", "Toolchain")
    lib, = [p for p in data(LAKE / "lake-manifest.json")["packages"] if p["name"] == "mathlib"]
    require(lib["rev"] == env["mathlib"] and lib["inputRev"] == "v4.19.0", "Mathlib revision")
    copy = logs / SOURCE.name
    require(read(copy) == instrument(lean), "Changed audit copy")
    for label, path in [("baseline", SOURCE), ("extended", copy)]:
        folder = logs / label
        result = data(folder / "completion.json")
        require(result["exit_code"] == 0 and result["source_sha256"] == sha(path), label)
        require(Path(result["command"][-1]).resolve() == path.resolve(), "Wrong input")
        require((folder / "MaisO51.olean").stat().st_size > 0, "Missing build output")
        require(not read(folder / "stderr.log").strip(), "Unexpected compiler diagnostics")
        samples = [json.loads(row) for row in read(folder / "stats.jsonl").splitlines()]
        require(any(s["pid"] == result["pid"] and s.get("cpu_seconds", 0) > 0 and
                    s.get("peak_rss_bytes", 0) > 0 for s in samples), "Missing compiler samples")
    old = ["MaisO51."+n for n in re.findall(r"^#print axioms (\w+)$", lean, re.M)]
    require(len(old) == 21 and set(old) <= table.keys(), "Historical list")
    baseline = read(logs / "baseline/stdout.log").splitlines()
    require(baseline == [l for l in read(HISTORY).splitlines() if l.startswith("'MaisO51.")],
            "Historical audit disagrees")
    reject(axioms, baseline[:-1], old)
    reject(axioms, baseline+[baseline[-1]], old)
    reject(axioms, [baseline[0].replace("propext", "sorryAx")]+baseline[1:], old)
    reject(axioms, [baseline[0].replace("propext", "localOracle")]+baseline[1:], old)
    axioms(baseline, old)
    extra = [n for n in table if n not in old]
    lines = read(logs / "extended/stdout.log").splitlines()
    confirmed = axioms(lines[:len(table)], old+extra)
    names = []
    for line in lines[len(table):]:
        parts = line.split()
        if len(parts) == 2 and parts[0] == "M91DECL":
            names.append(parts[1])
        else:
            require(len(parts) == 3 and parts[0] == "M91EDGE", "Unexpected diagnostic")
            _, src, dep = parts
            require(src in table and dep in table and dep not in table[src]["uses"], "Bad edge")
            table[src]["uses"].append(dep)
    require(names == list(table), "Missing elaborated declaration")
    edges = {n: t["uses"] for n, t in table.items()}
    acyclic(edges)
    require(sum(map(len, edges.values())) == 17, "Local edges")
    return dict(environment=env, baseline=old, additional=extra, axiom_output=confirmed,
                declarations=table, direct_edges=17)


# Every original register entry gets either an obligation or an explicit disposition.
GROUPS = {
    "9.4": "LAW", "9.5": "SCALAR", "9.6": "AXIS EXIST", "9.7": "MOMENT", "9.8": "CHART",
    "9.10": "BUDGET BARRIER PEANO SIGN", "9.11": "SLOPE UNIQUE BIAS ORDER EQUAL",
    "9.12": "MIN RECOVER", "9.13": "COMPLEX SYSTEM ISOLATE FINITE",
    "9.14": "BEZOUT BOUND", "9.15": "TAIL CUT LIMIT TRIAL PARTICIPATE SMALL",
    "9.16": "LABEL COUNT EVENTS", "9.17": "CELLS ALG COLLINS PROJECT DECIDE VALUES",
    "9.18": "SEAM MERGERS TEN CASES DRIVER SPOT",
    "9.19": "INVERSE POINT FAST RAY TASK1 TASK2 TASK3",
    "supplementary results": "STRICT AFFINE SYMMETRIC",
    "historical receipt": "REPLAY", "disproved": "COERCIVE FREEBIAS PRINTED ALLREGULAR",
    "unverified extension": "BENCH CENSUS",
}


def gaps(report):
    assembly = data(ASSEMBLY)
    require(sha(MASTER) == assembly["source_sha256"][MASTER.relative_to(ROOT).as_posix()],
            "Wrong target")
    require(sha(GRAPH) == assembly["direct_links"][GRAPH.relative_to(ROOT).as_posix()],
            "Wrong dependency graph")
    register = data(GRAPH)["nodes"]
    assignment = [(name, owner) for owner, group in GROUPS.items() for name in group.split()]
    require(Counter(k for k, _ in assignment) == Counter(register.keys()), "Register coverage")
    source_graph = {n: item["requires"] for n, item in register.items()}
    acyclic(source_graph)
    rows = re.findall(r"^\| (9\.\d+) \| ([\d. ]+) \| (.+) \|$", report, re.M)
    require([n for n, _, _ in rows] == [f"9.{i}" for i in range(2, 21)], "Roadmap coverage")
    graph = {"9.1": []}
    graph.update({n: deps.split() for n, deps, _ in rows})
    order = acyclic(graph)
    require(set(graph) == set(order) and order[-1] == "9.20", "Integration order")
    require({"9.18", "9.19"} <= set(graph["9.20"]), "Final coverage")
    require({"9.16", "9.17"} <= set(graph["9.19"]), "Missing classification")
    for name, owner in assignment:
        require(owner in graph or not owner.startswith("9."), name)
        if owner in graph:
            require(register[name]["status"] not in ("D", "U"), "Disallowed premise")
    return dict(planned_dependencies=graph, valid_order=order, unverified=dict((n, text)
                for n, _, text in rows), historical_dependencies=source_graph,
                register_disposition=dict(assignment),
                strengthened_goals={"9.13": "Use only escape v2",
                                    "9.14": "640 off-axis orbits and 1284 physical tuples",
                                    "9.15": "C < A, continuous limit and participation",
                                    "9.18": "C(1/2,1) > 18017/1048576",
                                    "9.19": "Master I-IV with finite output towers"})


def references(report):
    links = set()
    for target in re.findall(r"\]\(([^)]+)\)", report):
        path = (PAPER.parent / target).resolve()
        require(path.is_relative_to(ROOT) and (path == REPORT or path.is_file()), target)
        links.add(path)
    require(REPORT in links and MASTER in links and SOURCE in links, "Missing baseline anchors")
    return sorted(links - {REPORT})


def verify(logs):
    with stage("inventory-and-transcripts"):
        lean, report = read(SOURCE), read(PAPER)
        for bad in ("sorry", "admit", "axiom fake : False"):
            reject(clean, lean+"\n"+bad)
        reject(scan, lean, report.replace("| vVal_bounds |", "| omitted |"))
        table, headers = scan(lean, report)
        result = builds(logs, lean, table)
    with stage("proof-obligations"):
        reject(acyclic, {"A": ["B"], "B": ["A"]})
        reject(acyclic, {"A": ["unknown"]})
        reject(gaps, report.replace("| 9.19 | 9.16 9.17 |", "| 9.19 | 9.16 |"))
        result["gaps"] = gaps(report)
    with stage("external-algebra-checks"):
        def progress(label, count):
            emit("identity", label=label, completed=count, total=18)
        bad = headers.copy()
        key = "bias_pos_deriv_ppmm"
        bad[key] = bad[key].replace("3 * S", "4 * S")
        reject(comparisons, bad, progress)
        result["external_comparisons"] = comparisons(headers, progress)
        require(len(result["external_comparisons"]) == 18, "Algebra coverage")
    paths = [SOURCE, PAPER, HISTORY, MASTER, GRAPH, ASSEMBLY, ROOT / "PROBLEM.md",
             ROOT / "formal/source_correspondence.md", Path(__file__).resolve()]
    paths.extend(ROOT / "experiments" / name for name in [
        "run_m9_1_lean.py", "check_m9_1_links.py", "algebraic_candidates.py",
        "check_m8_1_objective.py", "exact_axis_certificate.py"])
    reject(references, report.replace("../results/milestone-8-2-", "milestone-8-2-"))
    paths.extend(references(report))
    result["supersedes"] = "9.1 draft v1 with stale relative register link"
    result["source_sha256"] = {p.relative_to(ROOT).as_posix(): sha(p) for p in paths}
    result["shared_project_sha256"] = {n: sha(LAKE / n)
                                      for n in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]}
    result["negative_controls"] = 13
    result["scope"] = "Algebraic baseline only. External comparisons and planned tasks are not Lean proofs."
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    out = verify(args.run_dir.resolve())
    if args.write_new:
        with REPORT.open("x", encoding="utf8", newline="\n") as f:
            json.dump(out, f, ensure_ascii=False, indent=2)
            f.write("\n")
    require(out == data(REPORT), "9.1 receipt mismatch")
    print("Verified 21 historical and 7 additional declarations, 17 edges, 18 external comparisons, "
          "61 register dispositions and 13 rejected mutations.")
