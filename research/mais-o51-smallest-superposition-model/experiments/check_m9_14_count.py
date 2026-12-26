"""Audit the milestone 9.14 uniform count and its Lean dependency chain."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_13_isolation import load, RESULT as BASE, verify as prior
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_14_lean import MODULES

PAPER = ROOT / "formal/milestone-9-14-count.md"
RESULT = ROOT / "certificates/milestone-9-14-count-v1.json"

CLAUSES = [
    "Fintype.card σ ≤ Fintype.card ι",
    "(hf : (openRoots f g).Finite) (d : σ → ℕ) (hd : ∀ i, (f i).totalDegree ≤ d i)",
    "(openRoots f g).ncard ≤ ∏ i, d i",
    "(hs : ∀ a ∈ S, ∃ p : A, openRoots f p = {a})",
    "S.Finite ∧ S.ncard ≤ ∏ i, d i",
    "V.Finite ∧ U.ncard * Fintype.card γ ≤ V.ncard",
    "z.2.1 ≠ 0 ∧ z.2.2.2 ≠ 0",
    "Function.Injective (signLift z)",
    "(commonSystem s w L m i).totalDegree ≤ (![5,5,6,4]",
    "(commonPhysical p m).ncard ≤ 300",
    "eval x (commonSystem s w L m 0) = x 0 ^ 3 *",
    "eval x (commonSystem s w L m 1) = x 0 ^ 2 *",
    "eval x (commonSystem s w L m 2) = x 0 ^ 3 *",
    "eval x (commonSystem s w L m 3) = x 0 ^ 2 *",
    "(mixedSystem s w L m i).totalDegree ≤ (![5,4,6,4]",
    "(mixedPhysical p m).ncard ≤ 120",
    "eval x (mixedSystem s w L m 0) = x 0 ^ 3 *",
    "eval x (mixedSystem s w L m 1) = x 0 ^ 2 *",
    "eval x (mixedSystem s w L m 2) = x 0 ^ 3 *",
    "eval x (mixedSystem s w L m 3) = x 0 ^ 2 *",
    "(affineSystem s w L m i).totalDegree ≤ (![5,5,4]",
    "(affinePhysical p m).ncard ≤ 50",
    "eval x (affineSystem s w L m 0) = x 0 ^ 2 *",
    "eval x (affineSystem s w L m 1) = x 0 ^ 3 *",
    "eval x (affineSystem s w L m 2) = x 0 ^ 2 *",
    "representatives p ⊆ countSet p m .common ∪ (otherSet p m ∪ reverseOrder '' otherSet (dual p) n)",
    "theorem representatives_bound {p : Parameters} (hp : Admissible p) : (representatives p).ncard ≤ 640",
    "theorem winners_bound {p : Parameters} (hp : Admissible p) : (winners p).ncard ≤ 1284",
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


def verify(prefix, base, fixed, ratio, bounds, common, isolation, logs):
    require(prior(prefix, base, fixed, ratio, bounds, common, isolation) == load(BASE), "9.13 prefix mismatch")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    compiler = load(prefix / "MaisO51.WinnerCount/completion.json")["command"][0]
    text = " ".join(" ".join(source(m).read_text(encoding="utf8").split()) for m in MODULES)
    check_clauses(text)
    for clause in CLAUSES:
        reject(check_clauses, text.replace(clause, "True"))
    for old, new in [("≤ 1284", "≤ 0"), ("≤ 640", "≤ 639"),
                     ("![5,4,6,4]", "![5,3,6,4]"), ("z.2.2.2 ≠ 0", "z.2.2.2 = 0")]:
        reject(check_clauses, text.replace(old, new))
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
    require(len(axioms) == 70 and len(proofs) == 49, "Unexpected inventory")
    # Check that every copied proof object in the final build matches the audited stage.
    for stage in [prefix, base, fixed, ratio, bounds, common, isolation]:
        for record in stage.glob("*/completion.json"):
            module = record.parent.name
            rel = Path("lib", module.replace(".", "/") + ".olean")
            require(sha(stage / rel) == sha(logs / rel), "Changed dependency " + module)
    files = [BASE, PAPER, ROOT / "results/milestone-8-7-isolation-audit.md",
             ROOT / "certificates/milestone-8-7-equations-v1.json",
             ROOT / "certificates/milestone-8-7-count-v1.json", ROOT / "experiments/run_m9_14_lean.py", Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="9.14. Affine Bezout on a principal open, lift counts, 640 representatives and 1284 winners.",
                axioms=axioms, theorems=proofs,
                negative_controls=len(CLAUSES)+6+len(MODULES),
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
    parser.add_argument("--isolation", required=True, type=Path)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.prefix.resolve(), args.base.resolve(), args.fixed.resolve(), args.ratio.resolve(), args.bounds.resolve(), args.common.resolve(), args.isolation.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Uniform count receipt changed")
    print("9.14 chain verified. Six modules contain", len(report["theorems"]), "theorems,",
           report["negative_controls"], "negative controls.")
