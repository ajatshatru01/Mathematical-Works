"""Replay the 9.7 audit and check the off-axis stationary system build."""
import argparse
from itertools import product
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_7_moments import RESULT as BASE, CODES, inspect_module, verify as verify_chambers
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_8_lean import MODULES98, MODULES97

RESULT = ROOT / "certificates/milestone-9-8-stationarity-v1.json"
PAPER = ROOT / "formal/milestone-9-8-stationarity.md"
CLAUSES = [
    "(s = -1 ∨ s = 1) ∧ 0 < x.1 ∧ 0 < x.2.1",
    "(x.2.1^2/x.1,s*x.2.1,x.2.2.2)",
    "closedChamber c x.1 (s*x.2.1) x.2.2.1 ∧ closedChamber d (x.2.1^2/x.1) (s*x.2.1) x.2.2.2",
    "chamberLoss p.S c (firstInput s x) + p.I * chamberLoss p.S d (secondInput s x) + 2*p.lam*x.2.1^2",
    "fourZero f x ↔ HasFDerivAt (𝕜 := ℝ) f 0 x",
    "ContDiffAt ℝ 1 (physicalLoss p) (coords z)",
    "Candidate p z ↔ HasFDerivAt (𝕜 := ℝ) (jointExtension p s c d) 0 x",
    "clearedPiece S c k A z b = 12*k^3*A^2*z * chamberLoss S c (A/k,z,b)",
    "def clearing (x : Physical) : ℝ := 12*x.1^3*x.2.1^5",
    "numerator p s c d x = clearing x * jointExtension p s c d x",
    "0 < clearing x ∧ 0 < x.1 * clearing x ∧ 0 < x.2.1 * clearing x",
    "x.1 * part₁ N x - 3*N x = 0 ∧ x.2.1 * part₂ N x - 5*N x = 0",
    "part₃ N x = 0 ∧ part₄ N x = 0 ∧ N x - u*clearing x = 0",
    "Equations N x u ↔ HasFDerivAt (𝕜 := ℝ) f 0 x ∧ f x = u",
    "if i.1 then 1 else -1",
    "([true] ×ˢ (positiveCodes ×ˢ positiveCodes)) ++ ([false] ×ˢ (negativeCodes ×ˢ negativeCodes))",
    "systems.length = 72 ∧ systems.Nodup",
    "JointDomain (systemSign i) x ∧ Compatible (systemSign i) i.2.1 i.2.2 x",
    "Equations (numerator p (systemSign i) i.2.1 i.2.2) x u",
    "∃ i ∈ systems, ∃ x, SystemRoot p i x u ∧ SameOrbit (chartMap (sheetPoint (systemSign i) x)) z",
    "Equations (numerator p s c d) x u ↔ Candidate p z ∧ loss p z = u",
    "Covered p z u ↔ Candidate p z ∧ loss p z = u",
    "(hz : ¬ Axis z) (hw : Winner p z) : Covered p z (loss p z)",
    "Poly4 (part₃ N) ∧ Poly4 (part₄ N) ∧ Poly4 (fun x => N x - u*clearing x)",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Missing stationarity clause " + clause)


def inspect_sources(texts):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(texts), flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("12*x.1^3*x.2.1^5", "12*x.1^3*x.2.1^4"))
    reject(check_clauses, clean.replace("5*N x", "6*N x"))
    reject(check_clauses, clean.replace("if i.1 then 1 else -1", "if i.1 then -1 else 1"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])


def dead_chamber_test():
    # S=1/2, I=1, lambda=1/6, positive sheet, both biases -3.
    # In this interior H=(1+t^2)/3, so N=4*a^3*(t^5+t^7).
    a = t = 1
    n = 4*a**3*(t**5+t**7)
    da = 12*a**2*(t**5+t**7)
    dt = 4*a**3*(5*t**4+7*t**6)
    # Both bias derivatives are zero. Clear the denominator at u=2/3.
    require(a*da == 3*n and 3*n == 2*12*a**3*t**5, "Bad dead chamber example")
    require(t*dt == 6*n and t*dt-5*n == 8, "Failed to distinguish the false stationary root")
    return dict(n=n, da=da, dt=dt, correct_residual=t*dt-5*n, altered_residual=t*dt-6*n)


def boundary_checks():
    counts = [0]*5
    for sign, name in [(1, "positiveCodes"), (-1, "negativeCodes")]:
        masks = {c+d for c, d in product(CODES[name], repeat=2)}
        require(len(masks) == 36, "Duplicate pair")
        for a, t, b, r in product(range(1, 4), range(1, 4), range(-6, 5), range(-6, 5)):
            z = sign*t
            # Multiply every second-output argument by positive a.
            corners = (b, b+a, b+z, b+a+z, a*r, a*r+t*t, a*(r+z), a*(r+z)+t*t)
            choices = ["+-" if x == 0 else "+" if x > 0 else "-" for x in corners]
            require(all("".join(bits) in masks for bits in product(*choices)), "Uncovered corner")
            counts[corners.count(0)] += 1
    require(counts[4] == 6 and sum(counts) == 2178, "Incomplete joint grid")
    return dict(cases_by_zero_count=counts)


def verify(logs):
    base = verify_chambers(logs)
    require(base == load(BASE), "9.7 receipt mismatch")
    compiler = load(logs / MODULES97[-1] / "completion.json")["command"][0]
    texts = [source(name).read_text(encoding="utf8") for name in MODULES98]
    inspect_sources(texts)
    inspected, proofs = {}, []
    modules = base["modules"].copy()
    for i, (name, text) in enumerate(zip(MODULES98, texts), 1):
        folder = logs / name
        meta = load(folder / "completion.json")
        path = source(name)
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        modules[name] = sha(path)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["index"] == i and meta["total"] == len(MODULES98) and
                meta["source_sha256"] == modules[name] and target.is_file() and
                meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                    "-DwarningAsError=true", "-o", str(target), str(path)],
                "Invalid compilation record for " + name)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
        audit, theorems = inspect_module(text, (folder / "stdout.log").read_text(encoding="utf8"))
        inspected.update(audit)
        proofs.extend(theorems)
    require(len(inspected) == 56 and len(proofs) == 34, "Unexpected declaration count")
    inputs = [BASE, PAPER, ROOT / "results/milestone-8-10-master-theorem.md",
              ROOT / "results/milestone-8-4-coverage-audit.md",
              ROOT / "experiments/run_m9_8_lean.py", Path(__file__).resolve()]
    return dict(scope="Off-axis C1 loss and exact coverage by 72 cleared stationary systems.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + MODULES98),
                modules=modules, axioms=inspected, theorems=proofs, grid=boundary_checks(),
                false_root=dead_chamber_test(),
                negative_controls=len(CLAUSES)+6+len(MODULES98),
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Stationarity receipt differs from build")
    print("9.7 replayed. All 72 stationary systems verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
