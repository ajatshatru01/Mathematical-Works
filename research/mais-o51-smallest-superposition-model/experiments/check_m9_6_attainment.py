"""Replay the pinned 9.5 checks, then validate the attainment theorem and its axiom report."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_5_scalar import RESULT as BASE, verify as verify_scalar
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_6_lean import ATTAINMENT, SCALAR

RESULT = ROOT / "certificates/milestone-9-6-attainment-v1.json"
PAPER = ROOT / "formal/milestone-9-6-attainment.md"

# Guard the source correspondence separately from Lean's proof checking.
CLAUSES = [
    "vVal S ≤ scalarLoss S 0 0 b ∧ (scalarLoss S 0 0 b = vVal S ↔ b = muVal S)",
    "axisFamily p.S p.I z ↔ Axis z ∧ loss p z = axisValue p.S p.I",
    "axisValue p.S p.I < loss p ⟨0,0,u,v⟩",
    "Real.sqrt (3 * vVal S / qVal S)",
    "(1 + signalRatio S) / (1 - signalRatio S)",
    "signalRatio S < 1",
    "(hf : scalarLoss S a r b ≤ vVal S) : a ≤ signalCap S",
    "z.w₁^2 ≤ signalCap p.S ∧ z.w₂^2 ≤ signalCap p.S ∧ |z.w₁ * z.w₂| ≤ signalCap p.S",
    "(hb : b ≤ -(a + |r|)) : scalarLoss S a r b = qVal S / 3",
    "S^2 * (relu b)^2 ≤ scalarLoss S a r b",
    "-2 * signalCap S < b ∧ b ≤ Real.sqrt (vVal S) / S",
    "abbrev Physical := ℝ × ℝ × ℝ × ℝ",
    "physicalLoss (p : Parameters) (x : Physical) : ℝ := loss p (unpack x)",
    "Continuous (physicalLoss p)",
    "coords '' {z | loss p z ≤ axisValue p.S p.I}",
    "axisSublevel p ⊆ axisBox p.S",
    "IsCompact (axisSublevel p)",
    "theorem winner_exists (hp : Admissible p) : ∃ z, Winner p z",
    "theorem attainment_target : AttainmentTarget :=",
    "physicalLoss p (0,0,-k,-k) = (1 + p.I) * (qVal p.S / 3)",
    "¬ Tendsto (physicalLoss p) (cocompact Physical) atTop",
    "∃! m, MinimumAt p m",
]


def check_clauses(text):
    for token in CLAUSES:
        require(token in text, "Missing attainment clause " + token)


def inspect_proof(text, output):
    names = declarations(text)
    proofs = re.findall(r"^theorem (\w+)", text, re.M)
    require(len(set(names)) == len(names) == 36 and len(proofs) == 29 and
            names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Inventory mismatch")
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("S^2 * (relu b)^2", "S * (relu b)^2"))
    reject(check_clauses, clean.replace("¬ Tendsto (physicalLoss p)", "Tendsto (physicalLoss p)"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])
    full = ["MaisO51." + n for n in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), full)
    return audit_output(output, full), ["MaisO51." + n for n in proofs]


def verify(logs):
    base = verify_scalar(logs)
    require(base == load(BASE), "9.5 receipt mismatch")
    folder = logs / ATTAINMENT
    meta = load(folder / "completion.json")
    path = source(ATTAINMENT)
    target = logs / "lib/MaisO51/Attainment.olean"
    compiler = load(logs / SCALAR / "completion.json")["command"][0]
    require(meta["exit_code"] == 0 and "reused_from" not in meta and
            meta["source_sha256"] == sha(path) and target.is_file() and
            meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                "-DwarningAsError=true", "-o", str(target), str(path)],
            "Invalid compilation record")
    require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
    inspected, proofs = inspect_proof(path.read_text(encoding="utf8"),
                                      (folder / "stdout.log").read_text(encoding="utf8"))
    inputs = [BASE, PAPER, ROOT / "results/milestone-8-10-master-theorem.md",
              ROOT / "experiments/run_m9_6_lean.py", Path(__file__).resolve()]
    return dict(scope="AttainmentTarget, exact axes, sublevel bounds and failure of global coercivity.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + [ATTAINMENT]),
                modules={**base["modules"], ATTAINMENT: sha(path)}, axioms=inspected, theorems=proofs,
                negative_controls=len(CLAUSES)+6,
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Attainment receipt differs from build")
    print("9.5 replayed. AttainmentTarget verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
