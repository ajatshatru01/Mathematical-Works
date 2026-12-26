"""Verify the milestone 9.13 including mixed cancellation, finiteness and isolation."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_13_balance import load, RESULT as BASE, verify as prior
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_13_mixed import MODULES

PAPER = ROOT / "formal/milestone-9-13-isolation.md"
RESULT = ROOT / "certificates/milestone-9-13-isolation-v1.json"

CLAUSES = [
    "(ht : v (T/r) < 1) (hy : v (H/r) < 1) (hz : v (K/r) < 1)",
    "v (1+2*t) < 1",
    "v (y - c (6*s/(s-1))) < 1",
    "v (z - c (1/2-s/2)) < 1",
    "(hp : (6*s/(s-1))^4 + 6*(1/2-s/2)^2*w ≠ 0)",
    "(hm : MinimumAt p m) : NoRatioPole p m .mixed",
    "(hm : MinimumAt p m) (i : WeakKind) : FiniteProjections p m i",
    "theorem winning_finiteness {p : Parameters} (hp : Admissible p) : (representatives p).Finite ∧ (winners p).Finite",
    "(hm : Selected p m) : (rootSet p m).Finite",
    "∀ z : LevelPoint, z.1 ≠ 0 → (z ∈ Z ↔ z ∈ levelLocus p m i)",
    "∃ U : Set LevelPoint, IsOpen U ∧ z ∈ U ∧ U ∩ Z = {z}",
    "(winners p).ncard = 2 * ((representatives p).ncard + AxisCount p)",
    "(hm : MinimumAt p m) (i : WeakKind) : (levelLocus p m i).Finite",
    "affineLocus p m = dropAffine '' levelLocus p m .affine",
    "(hm : MinimumAt p m) : (affineLocus p m).Finite",
    "∀ z : AffinePoint, z.1 ≠ 0 → (z ∈ Z ↔ z ∈ affineLocus p m)",
    "∃ U : Set AffinePoint, IsOpen U ∧ z ∈ U ∧ U ∩ Z = {z}",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Lost clause " + clause)


def inspect_module(text, output):
    names = declarations(text)
    require(names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Missing declaration")
    inventory = ["MaisO51." + n for n in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), inventory)
    return audit_output(output, inventory), re.findall(r"^theorem (\w+)", text, re.M)


def verify(prefix, base, fixed, ratio, bounds, common, logs):
    require(prior(prefix, base, fixed, ratio, bounds, common) == load(BASE), "9.13 prefix mismatch")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    compiler = load(prefix / "MaisO51.WinnerCount/completion.json")["command"][0]
    text = " ".join(" ".join(source(m).read_text(encoding="utf8").split()) for m in MODULES)
    check_clauses(text)
    for clause in CLAUSES:
        reject(check_clauses, text.replace(clause, "True"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])
    axioms, proofs = {}, []
    for i, name in enumerate(MODULES, 1):
        folder = logs / name
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        path = source(name)
        meta = load(folder / "completion.json")
        require(meta["exit_code"] == 0 and meta["index"] == i and meta["total"] == len(MODULES)
                and meta["source_sha256"] == sha(path) and target.is_file()
                and meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                        "-DwarningAsError=true", "-o", str(target), str(path)]
                and not (folder / "stderr.log").read_bytes(), "Invalid build for " + name)
        audit, thms = inspect_module(path.read_text(encoding="utf8"),
                                     (folder / "stdout.log").read_text(encoding="utf8"))
        axioms.update(audit)
        proofs.extend(thms)
    require(len(axioms) == 32 and len(proofs) == 23, "Unexpected inventory")
    # Check that every copied proof object in the final build matches the audited stage.
    receipts = [load(ROOT / ("certificates/milestone-9-13-" + stage + "-v1.json"))
                for stage in ["progress", "fixed", "affine", "dominance", "common"]]
    for stage in [prefix, base, fixed, ratio, bounds, common]:
        for record in stage.glob("*/completion.json"):
            module = record.parent.name
            rel = Path("lib", module.replace(".", "/") + ".olean")
            require(sha(stage / rel) == sha(logs / rel), "Changed dependency " + module)
    totals = dict(theorems=len(proofs)+sum(len(r["theorems"]) for r in receipts),
                  declarations=len(axioms)+sum(len(r["axioms"]) for r in receipts),
                  controls=len(CLAUSES)+3+sum(r["negative_controls"] for r in receipts))
    require(totals == dict(theorems=122, declarations=162, controls=79), "Audit totals changed")
    files = [BASE, PAPER, ROOT / "results/milestone-8-7-isolation-audit.md",
             ROOT / "experiments/run_m9_13_ratio.py", ROOT / "experiments/run_m9_13_mixed.py", Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="9.13. All winning-level loci finite, complex isolation and physical finiteness. No uniform bound claimed.", axioms=axioms, theorems=proofs, totals=totals,
                negative_controls=len(CLAUSES)+2+len(MODULES),
                environment=load(BASE)["environment"],
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in files})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", required=True, type=Path)
    parser.add_argument("--fixed", required=True, type=Path)
    parser.add_argument("--ratio", required=True, type=Path)
    parser.add_argument("--bounds", required=True, type=Path)
    parser.add_argument("--common", required=True, type=Path)
    parser.add_argument("--base", required=True, type=Path)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.prefix.resolve(), args.base.resolve(), args.fixed.resolve(), args.ratio.resolve(), args.bounds.resolve(), args.common.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Progress receipt changed")
    print("9.13 chain verified. Final module contains", len(report["theorems"]), "theorems,",
           report["negative_controls"], "negative controls.")
