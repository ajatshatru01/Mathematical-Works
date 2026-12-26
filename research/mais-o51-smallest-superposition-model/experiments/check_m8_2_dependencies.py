"""Validate the register's graph and source bindings. No theorem proving."""
import argparse
import hashlib
import json
import math
import re
from collections import Counter
from copy import deepcopy
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTER = ROOT / "results/milestone-8-2-theorem-register.md"
REPORT = ROOT / "certificates/milestone-8-2-dependencies-v1.json"
LINK = re.compile(r"\]\(([^)]+)\)")
# Independent acceptance constraints, separate from parsing the declared edges.
TASKS = {
    "TASK1": "AXIS SCALAR EXIST",
    "TASK2": "EXIST CHART MIN RECOVER LABEL POINT COUNT BOUND BIAS",
    "TASK3": "CUT EVENTS RAY LIMIT COUNT PARTICIPATE",
}
RULES = {"1": "CHART", "2": "MIN", "3": "RECOVER", "4": "COUNT",
         "5": "EVENTS", "6": "CUT", "7": "LAW"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf8"))


def linked(file, text):
    paths = []
    for link in LINK.findall(text):
        path = (file.parent / link).resolve()
        require(path.is_relative_to(ROOT), f"External path {link}")
        if path != REPORT:
            require(path.is_file(), f"Missing evidence {link}")
            paths.append(path.relative_to(ROOT).as_posix())
    return paths


def parse():
    nodes = {}
    doc = REGISTER.read_text(encoding="utf8")
    sources = set(linked(REGISTER, doc))
    for line in doc.splitlines():
        if not line.startswith("|") or line.startswith(("| ID |", "|---")):
            continue
        key, kind, deps, claim, refs = (s.strip() for s in line.strip("|").split("|"))
        require(re.fullmatch("[A-Z0-9]+", key) and key not in nodes, f"Bad ID {key}")
        require(claim and kind in set("ACIEDU"), f"Bad status or claim {key}")
        parents = [] if deps == "-" else deps.split()
        require(len(set(parents)) == len(parents), f"Duplicate edge {key}")
        nodes[key] = dict(status=kind, requires=parents, claim=claim,
                          evidence=linked(REGISTER, refs))
    for file in [REGISTER, ROOT / "results/milestone-8-2-lemmas.md",
                 ROOT / "results/milestone-8-1-reconciliation.md"]:
        sources.add(file.relative_to(ROOT).as_posix())
        sources.update(linked(file, file.read_text(encoding="utf8")))
    sources.add(Path(__file__).resolve().relative_to(ROOT).as_posix())
    return nodes, sources


def validate(nodes):
    edges = {k: v["requires"] for k, v in nodes.items()}
    for key, parents in edges.items():
        require(nodes[key]["evidence"], f"Missing evidence on {key}")
        require(set(parents) <= nodes.keys(), f"Unknown prerequisite on {key}")
        if nodes[key]["status"] in ("A", "C", "I"):
            require(all(nodes[p]["status"] in ("A", "C", "I") for p in parents),
                    f"Inadmissible evidence for {key}")
    order = list(TopologicalSorter(edges).static_order())
    closure = {}
    for key in order:
        closure[key] = {key}.union(*(closure[p] for p in edges[key]))
    for key, deps in TASKS.items():
        require(key in nodes and nodes[key]["status"] == "A", f"Missing task {key}")
        require(set(deps.split()) <= closure[key], f"Incomplete {key}")
    require(set(RULES.values()) <= set.union(*(closure[k] for k in TASKS)),
            "Missing classification rule")
    for key, needed in {
        "EXIST": "AXIS SCALAR", "MIN": "EXIST CHART", "CUT": "TAIL MIN",
        "POINT": "PROJECT DECIDE RECOVER", "RAY": "EVENTS SMALL DECIDE",
        "PROJECT": "ALG COLLINS", "FAST": "VALUES INVERSE DECIDE",
        "BOUND": "COMPLEX ISOLATE BEZOUT FINITE", "COUNT": "FINITE LABEL",
        "SIGN": "PEANO BARRIER BUDGET", "PARTICIPATE": "TRIAL CUT",
    }.items():
        require(key in closure and set(needed.split()) <= closure[key], f"Incomplete {key}")
    for key in ("POINT", "RAY", "VALUES", "MIN"):
        require(closure[key].isdisjoint({"SIGN", "ORDER", "ISOLATE", "FINITE", "INVERSE"}),
                f"Unnecessary reduction on {key}")
    return order, {k: sorted(closure[k] - {k}) for k in TASKS}


def bound(record):
    charts = record["charts"]
    require([r["chart"] for r in charts] == ["++-+", "++--", "++++"], "Missing chart")
    products = [math.prod(row["degrees"]) for row in charts]
    require(products == [1568, 384, 343] == [r["isolated_complex_bound"] for r in charts],
            "Degree products")
    require(record["configuration_bound"] == 4+4*sum(products) == 9184, "Physical count")


def controls(nodes, degrees):
    bad = []
    for key, field, value in [
        ("LAW", "requires", ["CHART"]), ("MIN", "requires", ["ABSENT"]),
        ("SIGN", "requires", ["BUDGET", "PEANO"]), ("BOUND", "requires", ["BEZOUT"]),
        ("CHART", "requires", ["SPOT"]), ("CUT", "requires", ["BENCH"]),
        ("AXIS", "requires", ["FREEBIAS"]), ("LABEL", "evidence", []),
        ("VALUES", "requires", ["CHART", "CELLS", "FINITE"]),
    ]:
        copy = deepcopy(nodes)
        copy[key][field] = value
        bad.append((validate, copy))
    bad.append((bound, dict(degrees, configuration_bound=9183)))
    for check, value in bad:
        try:
            check(value)
        except ValueError:
            continue
        raise RuntimeError("Accepted a false graph or degree claim")
    return len(bad)


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def snapshot():
    nodes, sources = parse()
    degrees = read("certificates/fiber-equation-audit-v1.json")
    n = controls(nodes, degrees)
    order, tasks = validate(nodes)
    bound(degrees)
    completion = "certificates/milestone-7-completion-v1.json"
    pins = read("certificates/milestone-7-export-audit-v1.json")["files"].copy()
    pins.update(read(completion)["evidence"])
    new = {completion, "results/milestone-8-1-reconciliation.md",
           "results/milestone-8-2-theorem-register.md", "results/milestone-8-2-lemmas.md",
           "experiments/check_m8_1_objective.py", "experiments/check_m8_2_identities.py",
           "experiments/check_m8_2_dependencies.py"}
    require(sources - pins.keys() == new, f"Unexpected unpinned sources {sources-pins.keys()-new}")
    for name, field in [("completeness-model-correspondence", "source_hashes"),
                        ("inverse-event-transport", "source_hashes"),
                        ("end-to-end-completeness-audit", "source_sha256")]:
        for path, value in read(f"certificates/{name}-v1.json" if name != "inverse-event-transport"
                                else "certificates/inverse-event-transport-v2.json")[field].items():
            require(pins.get(path) == value, f"Historical hash mismatch {path}")
            sources.add(path)
    require(degrees["source"] == pins["experiments/audit_fiber_equations.py"], "Degree source")
    require(read("certificates/finite-fiber-identities-v1.json")["source"] ==
            pins["experiments/check_finite_fibers.py"], "Isolation identities source")
    hashes = {name: digest(name) for name in sorted(sources)}
    for name in sources - new:
        require(hashes[name] == pins[name], f"Frozen evidence changed {name}")
    counts = Counter(v["status"] for v in nodes.values())
    return dict(scope="Declared dependencies and file integrity only", nodes=nodes,
                statuses=dict(sorted(counts.items())), rules=RULES, task_ancestors=tasks,
                topological_order=order, edges=sum(len(v["requires"]) for v in nodes.values()),
                negative_controls=n, frozen_files=len(sources-new), source_sha256=hashes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-new", action="store_true", help="Create the first snapshot only")
    args = parser.parse_args()
    data = snapshot()
    if args.write_new:
        with REPORT.open("x", encoding="utf8", newline="\n") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(data == read(REPORT), "Register, graph or evidence changed since snapshot")
    print(len(data["nodes"]), "nodes,", data["edges"], "edges,", data["statuses"])
    print(len(data["source_sha256"]), "files,", data["frozen_files"], "M7 pins,",
          data["negative_controls"], "false claims rejected")
