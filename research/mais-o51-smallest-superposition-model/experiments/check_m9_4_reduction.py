"""Replay the pinned 9.3 checks, then validate the scalar reduction and its axiom report."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_3_probability import RESULT as BASE, verify as verify_probability
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_4_lean import REDUCTION, PROBABILITY

RESULT = ROOT / "certificates/milestone-9-4-reduction-v1.json"
PAPER = ROOT / "formal/milestone-9-4-reduction.md"

# Guard the source correspondence separately from Lean's proof checking.
CLAUSES = [
    "∫ x, (x - relu (a * x + s)) ^ 2 ∂inputLaw S",
    "∫ xy, (xy.1 - relu (a * xy.1 + r * xy.2 + b)) ^ 2 ∂jointLaw S",
    "scalarLoss S a r b = ∫ y, conditionalLoss S a (b + r * y) ∂inputLaw S",
    "p.I * scalarLoss p.S (z.w₂ ^ 2) (z.w₁ * z.w₂) z.b₂",
    "loss ⟨p.S, p.I, 0⟩ z + 2 * p.lam * (z.w₁ * z.w₂)^2",
    "theorem symmetry_target : SymmetryTarget :=",
    "loss p (flipWeights z) = loss p z",
    "loss p z = p.I * loss (dual p) (exchangeFeatures z)",
    "if I ≤ 1 then z else exchangeFeatures z",
    "normalized p = ⟨p.S, min p.I (1 / p.I), p.lam / max 1 p.I⟩",
    "Admissible (normalized p) ∧ (normalized p).I ≤ 1",
    "max 1 p.I * penalty (p.lam / max 1 p.I) (orderedConfig p.I z)",
    "Winner p z ↔ Winner (normalized p) (orderedConfig p.I z)",
    "MinimumAt p (max 1 p.I * m) ↔ MinimumAt (normalized p) m",
    "axisValue p.S p.I = max 1 p.I * axisValue (normalized p).S (normalized p).I",
    "(x.σ = -1 ∨ x.σ = 1) ∧ 0 < x.a ∧ 0 < x.t",
    "⟨Real.sqrt x.a, x.σ * x.t / Real.sqrt x.a, x.b₁, x.b₂⟩",
    "ChartValid (chartCoords z) ↔ ¬ Axis z",
    "chartCoords (chartMap x) = x",
    "chartMap (chartCoords z) = z",
    "SameOrbit (chartMap x) z ↔ chartCoords z = x",
    "p.I * scalarLoss p.S (x.t ^ 2 / x.a) (x.σ * x.t) x.b₂ + 2 * p.lam * x.t ^ 2",
    "ContDiff ℝ ∞ (sheetInverse σ)",
    "coords (chartMap ⟨σ, v.1, v.2.1, v.2.2.1, v.2.2.2⟩)) u",
]


def check_clauses(text):
    for token in CLAUSES:
        require(token in text, "Missing reduction clause " + token)


def inspect_proof(text, output):
    names = declarations(text)
    proofs = re.findall(r"^theorem (\w+)", text, re.M)
    require(len(set(names)) == len(names) == 40 and len(proofs) == 31 and
            names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Inventory mismatch")
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("p.lam / max 1 p.I", "p.lam"))
    reject(check_clauses, clean.replace("x.σ * x.t / Real.sqrt x.a", "x.t / Real.sqrt x.a"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])
    full = ["MaisO51." + n for n in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), full)
    return audit_output(output, full), ["MaisO51." + n for n in proofs]


def verify(logs):
    base = verify_probability(logs)
    require(base == load(BASE), "9.3 receipt mismatch")
    folder = logs / REDUCTION
    meta = load(folder / "completion.json")
    path = source(REDUCTION)
    target = logs / "lib/MaisO51/Reduction.olean"
    compiler = load(logs / PROBABILITY / "completion.json")["command"][0]
    require(meta["exit_code"] == 0 and "reused_from" not in meta and
            meta["source_sha256"] == sha(path) and target.is_file() and
            meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                "-DwarningAsError=true", "-o", str(target), str(path)],
            "Invalid compilation record")
    require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
    inspected, proofs = inspect_proof(path.read_text(encoding="utf8"),
                                      (folder / "stdout.log").read_text(encoding="utf8"))
    inputs = [BASE, PAPER, ROOT / "results/scalar-reduction-theorems.md",
              ROOT / "experiments/run_m9_4_lean.py", Path(__file__).resolve()]
    return dict(scope="Scalar loss, SymmetryTarget, normalization and signed coordinates.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + [REDUCTION]),
                modules={**base["modules"], REDUCTION: sha(path)}, axioms=inspected, theorems=proofs,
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
    require(report == load(RESULT), "Reduction receipt differs from build")
    print("ProbabilityTarget replayed. SymmetryTarget verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
