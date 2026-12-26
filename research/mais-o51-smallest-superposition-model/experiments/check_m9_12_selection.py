"""Replay the 9.12 Lean selection, orbit and counting proofs and check their statements."""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_11_charts import RESULT as BASE, verify as verify_charts, inspect_module
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_12_lean import MODULES912, MODULES911

RESULT = ROOT / "certificates/milestone-9-12-selection-v1.json"
PAPER = ROOT / "formal/milestone-9-12-selection.md"
CLAUSES = [
    "∃ i ∈ systems, ∃ y, SystemRoot p i y u ∧ sheetPoint (systemSign i) y = x",
    "u ≤ axisValue p.S p.I ∧ (u = axisValue p.S p.I ∨ ∃ x, RootAt p x u) ∧ ¬ ∃ y h, RootAt p y h ∧ h < u",
    "SystemSelected p u ↔ Selected p u",
    "SystemSelected p u ↔ MinimumAt p u",
    "∃! u, SystemSelected p u",
    "Winner p z ↔ (Candidate p z ∧ loss p z = u) ∨ (u = axisValue p.S p.I ∧ axisFamily p.S p.I z)",
    "Winner p z ↔ (∃ x ∈ rootSet p u, SameOrbit (chartMap x) z) ∨ (u = axisValue p.S p.I ∧ axisFamily p.S p.I z)",
    "Winner p z ∧ ¬ Axis z ↔ RootAt p (chartCoords z) u",
    "Winner p z ∧ Axis z ↔ u = axisValue p.S p.I ∧ axisFamily p.S p.I z",
    "Coexistence p ↔ u = axisValue p.S p.I ∧ (rootSet p u).Nonempty",
    "Superposition p ↔ u < axisValue p.S p.I",
    "z.w₁ * z.w₂ < 0 ∧ 0 < z.b₁ ∧ 0 < z.b₂ ∧ (|z.w₁| = |z.w₂| → p.I = 1) ∧ ∃! y, Representative p y ∧ SameOrbit y z",
    "↥(rootSet p u) ≃ ↥(representatives p)",
    "toFun x := ⟨chartMap x.val,root_wins hp hu x.property⟩",
    "invFun y := ⟨chartCoords y.val,",
    "(h : SameOrbit (chartMap x) z) (k : SameOrbit (chartMap y) z) : x = y",
    "NonaxisTie p ↔ ∃ x ∈ rootSet p u, ∃ y ∈ rootSet p u, x ≠ y",
    "Winner p (exchangeFeatures z) ∧ ¬ SameOrbit z (exchangeFeatures z)",
    "MinimumAt p (axisValue p.S p.I) ∧ (if j then 1 ≤ p.I else p.I ≤ 1)",
    "if j then ⟨0,1,muVal p.S,0⟩ else ⟨1,0,0,muVal p.S⟩",
    "if q.1 then flipWeights (basePoint p q.2) else basePoint p q.2",
    "Bool × (↥(rootSet p u) ⊕ ↥(axisLabels p)) ≃ ↥(winners p)",
    "(systemWinnerEquiv hp hu (s,.inl x)).val = if s then flipWeights (chartMap x.val) else chartMap x.val",
    "(systemWinnerEquiv hp hu (s,.inr j)).val = if s then flipWeights (axisBase p j.val) else axisBase p j.val",
    "SameOrbit (signedLift p x) (signedLift p y) ↔ x.2 = y.2",
    "OrbitTie p ↔ ∃ i j : OrbitKey p, i ≠ j",
    "(axisLabels p).ncard = AxisCount p",
    "(winners p).Finite ↔ (representatives p).Finite",
    "(rootSet p u).Finite ↔ (representatives p).Finite",
    "(hf : (representatives p).Finite) : (winners p).ncard = 2 * ((representatives p).ncard + AxisCount p)",
    "(hf : (rootSet p u).Finite) : (winners p).Finite ∧ (winners p).ncard = 2 * ((rootSet p u).ncard + (if u = axisValue p.S p.I then (if p.I = 1 then 2 else 1) else 0))",
    "CandidateTarget ↔ CandidateFormula",
    "WinnerTarget ↔ CandidateFormula ∧ ∀ p, Admissible p → (representatives p).Finite ∧ (representatives p).ncard ≤ 640",
]
MUTATIONS = [
    ("h < u", "h ≤ u"), ("u ≤ axisValue", "u < axisValue"),
    ("∃! u, SystemSelected", "∃ u, SystemSelected"),
    ("∨ (u = axisValue p.S p.I ∧ axisFamily p.S p.I z)", ""),
    ("then 1 ≤ p.I", "then 1 < p.I"), ("else p.I ≤ 1", "else p.I < 1"),
    ("flipWeights (basePoint p q.2)", "basePoint p q.2"),
    ("x.2 = y.2", "x = y"), ("x ≠ y", "x = y"),
    ("(hf : (representatives p).Finite)", ""), ("2 * ((rootSet", "1 * ((rootSet"),
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Missing selection clause " + clause)


def inspect_sources(texts):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(texts), flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    for old, new in MUTATIONS:
        reject(check_clauses, clean.replace(old, new))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])


def synthetic_checks():
    """Check the selector and count on finite mock relations, not stationary solutions."""
    axis = Q(1)
    mu = Q(1, 4)
    bases = [(2, -1, Q(1, 4), Q(1, 8)), (1, -2, Q(1, 8), Q(1, 4)),
             (1, -1, Q(1, 8), Q(1, 8))]
    first, second = (1, 0, 0, mu), (0, 1, mu, 0)

    def lifts(z):
        a, b, c, d = z
        return {z, (-a, -b, c, d)}

    counts = dict(cases=0, coexistence=0, off_axis_ties=0, duplicate_winning_codes=0)
    for importance, costs, repeat in product([Q(1, 2), Q(1), Q(2)],
            product([None, Q(1, 2), axis, Q(3, 2)], repeat=3), [False, True]):
        rows = [(x, v) for x, v in zip(bases, costs) if v is not None]
        if repeat and rows:
            rows.append(rows[0])
        candidates = {axis, Q(0), Q(2)} | {v for _, v in rows}
        selected = {u for u in candidates if u <= axis and
                    (u == axis or any(v == u for _, v in rows)) and
                    not any(v < u for _, v in rows)}
        # Independently minimize the expanded physical list, including both axes.
        scale = min(1, importance)
        weighted = [(first, importance / scale), (second, Q(1) / scale)]
        weighted += [(x, v) for x, v in zip(bases, costs) if v is not None]
        minimum = min(v for _, v in weighted)
        expected = set().union(*(lifts(x) for x, v in weighted if v == minimum))
        require(selected == {minimum}, "Incorrect synthetic minimum")
        roots = {x for x, v in rows if v == minimum}
        winners = set().union(*(lifts(x) for x in roots))
        if minimum == axis:
            if importance <= 1:
                winners |= lifts(first)
            if 1 <= importance:
                winners |= lifts(second)
        require(winners == expected, "Lost or extraneous physical winner")
        require(len(winners) == 2 * (len(roots) + (minimum == axis) * (1 + (importance == 1))),
                "Incorrect synthetic count")
        counts["cases"] += 1
        counts["coexistence"] += int(minimum == axis and bool(roots))
        counts["off_axis_ties"] += int(len(roots) > 1)
        counts["duplicate_winning_codes"] += int(sum(v == minimum for _, v in rows) > len(roots))
    return counts


def verify(logs):
    base = verify_charts(logs)
    require(base == load(BASE), "9.11 receipt mismatch")
    compiler = load(logs / MODULES911[-1] / "completion.json")["command"][0]
    texts = [source(name).read_text(encoding="utf8") for name in MODULES912]
    inspect_sources(texts)
    inspected, proofs = {}, []
    modules = base["modules"].copy()
    for i, (name, text) in enumerate(zip(MODULES912, texts), 1):
        folder = logs / name
        meta = load(folder / "completion.json")
        path = source(name)
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        modules[name] = sha(path)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["index"] == i and meta["total"] == len(MODULES912) and
                meta["source_sha256"] == modules[name] and target.is_file() and
                meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                    "-DwarningAsError=true", "-o", str(target), str(path)],
                "Invalid compilation record for " + name)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
        audit, theorems = inspect_module(text, (folder / "stdout.log").read_text(encoding="utf8"))
        inspected.update(audit)
        proofs.extend(theorems)
    require(len(inspected) == 62 and len(proofs) == 49, "Unexpected declaration count")
    inputs = [BASE, PAPER, ROOT / "formal/milestone-9-1-baseline.md",
              ROOT / "results/milestone-8-10-master-theorem.md",
              ROOT / "results/milestone-8-5-selection-audit.md",
              ROOT / "experiments/run_m9_12_lean.py", Path(__file__).resolve()]
    return dict(scope="Selection and sign-orbit recovery for all admissible inputs. Physical count conditional on finiteness.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + MODULES912),
                modules=modules, axioms=inspected, theorems=proofs,
                synthetic=synthetic_checks(),
                negative_controls=len(CLAUSES)+len(MUTATIONS)+3+len(MODULES912),
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Selection and orbit recovery receipt differs from build")
    print("9.11 replayed. Selection and orbit recovery verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
