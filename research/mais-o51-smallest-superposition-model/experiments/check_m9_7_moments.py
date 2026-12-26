"""Audit both moment modules against a fresh dependency build and the signed code table."""
import argparse
from itertools import product
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_6_attainment import RESULT as BASE, verify as verify_attainment
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_7_lean import MODULES97, ATTAINMENT

RESULT = ROOT / "certificates/milestone-9-7-moments-v1.json"
PAPER = ROOT / "formal/milestone-9-7-moments.md"
CODES = {
    "positiveCodes": ["----", "---+", "--++", "-+-+", "-+++", "++++"],
    "negativeCodes": ["----", "-+--", "-+-+", "++--", "++-+", "++++"],
}
CLAUSES = [
    "truncPow (n : ℕ) (t : ℝ) : ℝ := relu t ^ n",
    "ContDiff ℝ 1 (truncPow (n+2))",
    "∫ xy, truncPow 2 (b+a*xy.1+z*xy.2) ∂jointLaw S",
    "∫ xy, xy.1 * relu (b+a*xy.1+z*xy.2) ∂jointLaw S",
    "S^2 * T 0 2 b",
    "S*qVal S/3 * ((T 1 3 (b+a) - T 0 3 b) / a)",
    "S*qVal S/(3*z) * (T 2 3 (b+z) - T 0 3 b)",
    "qVal S^2/(12*z) * ((T 3 4 (b+a+z) - T 1 4 (b+a) - T 2 4 (b+z) + T 0 4 b) / a)",
    "predictionMoment S a z b = momentFormula truncatedTable S a z b",
    "HasDerivAt (fun t => predictionMoment S t z b) (2 * crossMoment S a z b) a",
    "scalarLoss S a z b = qVal S / 3 + predictionMoment S a z b - 2 * crossMoment S a z b",
    "scalarLoss S a z b = lossFormula truncatedTable S a z b",
    "scalarLoss S 0 z b = vVal S + ∫ y, (relu (b+z*y) - muVal S)^2 ∂inputLaw S",
    "if e then 0 ≤ s else s ≤ 0",
    "closedSide c.origin b ∧ closedSide c.signal (b+a) ∧ closedSide c.cross (b+z) ∧ closedSide c.both (b+a+z)",
    "if 0 < z then positiveCodes else negativeCodes",
    "if e then s^n else 0",
    "∃ c ∈ signedCodes z, closedChamber c a z b",
    "f x = g x ∧ ContDiffAt ℝ 1 f x ∧ ContDiffAt ℝ 1 g x",
    "HasFDerivAt f d x ∧ HasFDerivAt g d x",
    "HasDerivAt (fun t => momentFormula (branchTable c) S t z b) (2 * crossMoment S a z b) a",
    "c ∈ signedCodes x.2.1 ∧ FirstOrderMatch x (chamberLoss S c) (scalarAt S)",
    "fderiv ℝ (chamberLoss S c) x = fderiv ℝ (chamberLoss S d) x",
    "closedChamber ⟨false,i,j,true⟩ a a (-a)",
    "closedChamber ⟨i,true,false,j⟩ a (-a) 0",
    "closedChamber c (t^2/a) z b ↔",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Missing moment clause " + clause)


def check_codes(text):
    for name, row in CODES.items():
        table = text.split("def " + name + " : List CornerCode := ", 1)
        require(len(table) == 2, "Missing signed table")
        masks = re.findall(r"⟨(.*?)⟩", table[1].split("]", 1)[0])
        expected = [",".join("true" if s == "+" else "false" for s in code) for code in row]
        require(masks == expected, "Changed signed code list " + name)


def boundary_checks():
    # Twice the physical coordinates, so every test is exact integer arithmetic.
    witnesses = {}
    counts = [0, 0, 0]
    for sign, name in [(1, "positiveCodes"), (-1, "negativeCodes")]:
        for a, t, b in product((2, 4, 6), (2, 4, 6), range(-14, 9)):
            z = sign*t
            values = (b, b+a, b+z, b+a+z)
            allowed = [code for code in CODES[name] if all(
                (s == "+" and x >= 0) or (s == "-" and x <= 0) for s, x in zip(code, values))]
            zeros = values.count(0)
            require(len(allowed) == 2**zeros, "Missing assignment on a seam")
            counts[zeros] += 1
            if not zeros:
                witnesses.setdefault(name + "/" + allowed[0], [a, z, b])
    require(len(witnesses) == 12 and counts[2] == 6, "Incomplete exact grid")
    return dict(doubled_coordinates=witnesses, cases_by_zero_count=counts)


def inspect_sources(texts):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(texts), flags=re.S).split())
    check_clauses(clean)
    check_codes(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("qVal S^2/(12*z)", "qVal S^2/(6*z)"))
    reject(check_clauses, clean.replace("if e then 0 ≤ s else s ≤ 0", "if e then 0 < s else s < 0"))
    reject(check_codes, clean.replace("⟨false,false,true,true⟩", "⟨true,true,true,true⟩"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])


def inspect_module(text, output):
    names = declarations(text)
    proofs = re.findall(r"^theorem (\w+)", text, re.M)
    require(names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Inventory mismatch")
    full = ["MaisO51." + name for name in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), full)
    return audit_output(output, full), ["MaisO51." + name for name in proofs]


def verify(logs):
    base = verify_attainment(logs)
    require(base == load(BASE), "9.6 receipt mismatch")
    compiler = load(logs / ATTAINMENT / "completion.json")["command"][0]
    texts = [source(name).read_text(encoding="utf8") for name in MODULES97]
    inspect_sources(texts)
    inspected, proofs = {}, []
    modules = base["modules"].copy()
    for i, (name, text) in enumerate(zip(MODULES97, texts), 1):
        folder = logs / name
        meta = load(folder / "completion.json")
        path = source(name)
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        modules[name] = sha(path)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["index"] == i and meta["total"] == len(MODULES97) and
                meta["source_sha256"] == modules[name] and target.is_file() and
                meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                    "-DwarningAsError=true", "-o", str(target), str(path)],
                "Invalid compilation record for " + name)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
        audit, theorems = inspect_module(text, (folder / "stdout.log").read_text(encoding="utf8"))
        inspected.update(audit)
        proofs.extend(theorems)
    require(len(inspected) == 59 and len(proofs) == 37, "Unexpected declaration count")
    inputs = [BASE, PAPER, ROOT / "results/milestone-8-10-master-theorem.md",
              ROOT / "results/directive-foundations-2026-11-28.md",
              ROOT / "experiments/run_m9_7_lean.py", Path(__file__).resolve()]
    return dict(scope="Moments, signal derivative at fixed interference and bias, scalar extensions and first-order agreement.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + MODULES97),
                modules=modules, axioms=inspected, theorems=proofs, codes=CODES, grid=boundary_checks(),
                negative_controls=len(CLAUSES)+6+len(MODULES97),
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Moment receipt differs from build")
    print("9.6 replayed. All 12 scalar extensions verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
