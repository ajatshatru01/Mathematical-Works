"""Reidentify the five fixed winners and translate their orbit conventions."""
import argparse
import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "solver"))
from progress_log import emit, stage
import check_m8_3_master as master
import reconcile_established_cases as historical
import reconcile_independent_fixed_roots as physical
import reconcile_symmetric_cases as symmetric


def read(path):
    return json.loads((ROOT / path).read_bytes())


def cert(name):
    return read("certificates/" + name + ".json")


def pins(names, paths=()):
    files = list(paths) + ["certificates/" + n + ".json" for n in names]
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in sorted(files)}


def match(actual, expected, label):
    if actual != expected:
        raise ValueError(label)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("Accepted false claim in " + fn.__name__)


def run(part, check):
    if not __debug__:
        raise RuntimeError("Dependencies require assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    path = ROOT / f"certificates/milestone-8-9-{part}-v1.json"
    with stage("reconcile-" + part):
        data = json.loads(json.dumps(check()))
        if args.write_new:
            with path.open("x", encoding="utf8", newline="\n") as f:
                json.dump(data, f, indent=2)
                f.write("\n")
        match(data, read(path), "Receipt differs from replay")
    print("Verified", part, "with", data["negative_controls"], "direct false claims rejected.")


def count(I, axes, n, total):
    match(0 <= n <= 640, True, "Off-axis bound")
    a = (1 + int(Q(I) == 1)) if axes else 0
    match((2*(n+a), total <= 1284), (total, True), "Physical count")
    master.count(Q(I), axes, n, total)
    return dict(nonaxis_orbits=n, axis_orbits=a, configurations=total)


def inside(inner, outer):
    for (l, u), (a, b) in zip(inner, outer, strict=True):
        match(Q(a) < Q(l) <= Q(u) < Q(b), True, "Strict containment")


def corners(root, record):
    inside(record["physical_reconstruction_inside_independent_unique_box"], root["box"])
    (a, A), (t, T), b, e = [tuple(map(Q, pair)) for pair in root["box"]]
    match((a > 0, t > 0, root["sign"]), (True, True, -1), "Orientation domain")
    strong = 1 if a > T else 2 if A < t else None
    match(strong, record["strong_feature"], "Physical order")
    codes = []
    for (l, u), (x, y) in [(b, (a, A)), (e, (t*t/A, T*T/a))]:
        ranges = [(l, u), (l+x, u+y), (l-T, u-t), (l+x-T, u+y-t)]
        match(all(lo > 0 or hi < 0 for lo, hi in ranges), True, "Ambiguous corner")
        codes.append("".join("+" if lo > 0 else "-" for lo, hi in ranges))
    match(codes, record["physical_chambers"], "Corner signs")
    return dict(strong_feature=strong, physical_chambers=codes)


CASES = [
    ("asymmetric-fifth", ["1/5", "1", "1/200"], 2, False),
    ("third-3987", ["1/3", "1", "3987/1000000"], 2, False),
    ("unequal-four-fifths", ["4/5", "5", "1/100"], 1, False),
    ("symmetric-half", ["1/2", "1", "1/100"], 1, False),
    ("three-fifths-coexistence", ["3/5", "1", "exact-tie-three-fifths"], 1, True),
]


def verify():
    reject(count, 1, False, 2, 2)
    reject(count, 1, True, 1, 4)
    reject(count, 5, False, 1, 4)
    reject(inside, [(0, 1)], [(0, 2)])
    reject(inside, [(2, 1)], [(0, 3)])
    names = ["milestone-8-3-assembly-v1", "established-case-reconciliation-v1",
             "global-suite-replay", "independent-fixed-root-reconciliation-v1",
             "symmetric-case-reconciliation-v1"]
    with stage("master-and-provenance"):
        match(master.snapshot(), cert(names[0]), "Master point and crosswalk")
        old = cert(names[1])
        match(historical.verify(), old, "Historical evidence")
        suite = cert(names[2])
        rows = {tuple(row["params"]): row for row in suite["results"]}
        match(len(suite["results"]), len(CASES), "Suite size")
        match(set(rows), {tuple(p) for _, p, _, _ in CASES}, "Suite parameters")
        asym = cert(names[3])["records"]
        sym = cert(names[4])
    outcomes = []
    for k, (name, p, n, axes) in enumerate(CASES):
        with stage("physical-winner", case=name):
            source = rows[tuple(p)]
            report = read("experiments/output/" + source["report"])
            if k == 3:
                report = report["target"]
            match((report["params"], report["global_optimality_verified"]), (p, True), name)
            match(report["minimizer_orbits"], 1+int(axes), "Historical family count")
            match(report["weight_configurations"], source["weight_configurations"], name)
            result = dict(case=name, parameters=p, **count(p[1], axes, n, source["weight_configurations"]))
            if k < 3:
                root = cert(name + "-root-box")
                r = physical.reconcile(name, suite)
                match(json.loads(json.dumps(r)), asym[k], name)
                match((r["parameters"], r["simultaneous_sign_orbits"]), (p, n), name)
                result.update(corners(root, r))
                reject(corners, root, dict(r, strong_feature=3-r["strong_feature"]))
            else:
                if k == 3:
                    match(json.loads(json.dumps(symmetric.verify())), sym, "Symmetric transport")
                s = sym["records"][k-3]
                match((s["case"], s["configurations"]), (name, result["configurations"]), name)
                result.update(physical_chambers=["++-+", "++-+"])
            outcomes.append(result)
            emit("fixed-case", completed=k+1, total=len(CASES))
    patterns = sym["equal_importance_count_patterns"]
    match({tuple(row[:3]) for row in patterns},
          {(i & 1, (i >> 1) & 1, i >> 2) for i in range(1, 8)}, "Family coverage")
    for s, f, a, total in patterns:
        count(1, bool(a), s+2*f, total)
    return dict(scope="Root identity and multiplicities. Global exclusions inherited.",
                cases=outcomes, family_patterns=patterns, negative_controls=8,
                historical_evidence_files=len(old["evidence_sha256"]),
                source_sha256=pins(names, ["experiments/check_m8_9_fixed.py"]))


if __name__ == "__main__":
    run("fixed", verify)
