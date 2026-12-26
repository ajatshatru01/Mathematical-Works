"""Replay the pinned 9.4 checks, then validate the scalar minimum and its axiom report."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_4_reduction import RESULT as BASE, verify as verify_reduction
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_5_lean import SCALAR, REDUCTION

RESULT = ROOT / "certificates/milestone-9-5-scalar-v1.json"
PAPER = ROOT / "formal/milestone-9-5-scalar.md"

# Guard the source correspondence separately from Lean's proof checking.
CLAUSES = [
    "if a ≤ 1 then (1 - a) * muVal S else -a * (a - 1) / (a + 1)",
    "if a ≤ 1 then (1 - a)^2 * vVal S else qVal S * (a - 1)^2 / (3 * (a + 1)^2)",
    "{y : ℝ | 0 < a * y + s}.indicator (fun y => (a - 1) * y + s)",
    "conditionalLoss S a s = S * (relu s)^2 +",
    "conditionalLoss S a s = qVal S / 3",
    "conditionalLoss S a s = (1-a)^2 * vVal S + (s - (1-a) * muVal S)^2",
    "(hl : -a ≤ s) (hu : s ≤ 0) : conditionalLoss S a s = middleLoss S a s",
    "residual S a s = qVal S * (a+s) * (a*(a-1)+(a+1)*s) / (2*a^2)",
    "residual S a s = s + (a-1)*muVal S",
    "HasDerivAt (conditionalLoss S a) (2 * residual S a s) s",
    "ContDiff ℝ 1 (conditionalLoss S a)",
    "residual S a s = 0 ↔ s ≤ -a ∨ s = bestShift S a",
    "conditionalLoss S 0 s = vVal S + (relu s - muVal S)^2",
    "conditionalLoss S a s = scalarFloor S a ↔ s = bestShift S a",
    "scalarFloor S a < qVal S / 3",
    "scalarFloor S a = vVal S * (relu (1-a))^2 ↔ a ≤ 1",
    "(∀ᵐ y ∂inputLaw S, b + r*y = t) ↔ r = 0 ∧ b = t",
    "scalarLoss S a r b = scalarFloor S a ↔ r = 0 ∧ b = bestShift S a",
    "(ha : 0 ≤ a) {r : ℝ} (hr : r ≠ 0) (b : ℝ) : scalarFloor S a < scalarLoss S a r b",
    "a ≤ 1 ∧ r = 0 ∧ b = (1-a)*muVal S",
    "scalarLoss S a r b = 0 ↔ a = 1 ∧ r = 0 ∧ b = 0",
]


def check_clauses(text):
    for token in CLAUSES:
        require(token in text, "Missing scalar clause " + token)


def inspect_proof(text, output):
    names = declarations(text)
    proofs = re.findall(r"^theorem (\w+)", text, re.M)
    require(len(set(names)) == len(names) == 35 and len(proofs) == 31 and
            names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Inventory mismatch")
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("qVal S * (a - 1)^2 /", "(a - 1)^2 /"))
    reject(check_clauses, clean.replace("s ≤ -a ∨ s = bestShift S a", "s = bestShift S a"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])
    full = ["MaisO51." + n for n in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), full)
    return audit_output(output, full), ["MaisO51." + n for n in proofs]


def verify(logs):
    base = verify_reduction(logs)
    require(base == load(BASE), "9.4 receipt mismatch")
    folder = logs / SCALAR
    meta = load(folder / "completion.json")
    path = source(SCALAR)
    target = logs / "lib/MaisO51/Scalar.olean"
    compiler = load(logs / REDUCTION / "completion.json")["command"][0]
    require(meta["exit_code"] == 0 and "reused_from" not in meta and
            meta["source_sha256"] == sha(path) and target.is_file() and
            meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                "-DwarningAsError=true", "-o", str(target), str(path)],
            "Invalid compilation record")
    require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
    inspected, proofs = inspect_proof(path.read_text(encoding="utf8"),
                                      (folder / "stdout.log").read_text(encoding="utf8"))
    inputs = [BASE, PAPER, ROOT / "results/scalar-reduction-theorems.md",
              ROOT / "experiments/run_m9_5_lean.py", Path(__file__).resolve()]
    return dict(scope="Scalar branches, derivative and residual, exact minima and equality cases.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + [SCALAR]),
                modules={**base["modules"], SCALAR: sha(path)}, axioms=inspected, theorems=proofs,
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
    require(report == load(RESULT), "Scalar receipt differs from build")
    print("9.4 replayed. Scalar minimum verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
