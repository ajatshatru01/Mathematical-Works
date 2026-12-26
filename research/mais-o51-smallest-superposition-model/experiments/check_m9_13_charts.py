"""Verify the chart, projection and fixed-ratio additions to milestone 9.13."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_13_progress import load, RESULT as BASE, verify as prior
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_13_charts import MODULES

PAPER = ROOT / "formal/milestone-9-13-fixed.md"
RESULT = ROOT / "certificates/milestone-9-13-fixed-v1.json"

CLAUSES = [
    "∃ i r h k T, 0 < r ∧ 0 < T ∧ scalePoint r h k T = z",
    "chartE .common s r h T = 0 ∧ chartE i s (1/r) k T = 0",
    "chartB .common s r h + w*chartB i s (1/r) k - 2*C*T = 0",
    "Representative (dual p) (reverseOrder z)",
    "∀ c : ℂ, c ≠ 0 → V.valuation (seqConst c) = 1",
    "1 < V.valuation (seqVal f)",
    "(hr : r ≠ 0) : (scaleSet (levelLocus p m i) r).Finite",
    "(hr : r ≠ 0) : {z ∈ levelLocus p m i | z.1 = r}.Finite",
    "∀ r H K T : SeqField, 1 < V.valuation r →",
    "∃ U : Set LevelPoint, IsOpen U ∧ z ∈ U ∧ U ∩ Z = {z}",
    "(h : ∀ p, Admissible p → ∀ m, MinimumAt p m → ∀ i, NoRatioPole p m i)",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Lost clause " + clause)


def inspect_module(text, output):
    names = declarations(text.replace("instance seqCharZero", "def seqCharZero"))
    require(names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Missing declaration")
    inventory = ["MaisO51." + n for n in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), inventory)
    return audit_output(output, inventory), re.findall(r"^theorem (\w+)", text, re.M)


def verify(prefix, base, logs):
    require(prior(prefix, base) == load(BASE), "9.13 prefix mismatch")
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
    require(len(axioms) == 66 and len(proofs) == 41, "Unexpected inventory")
    files = [BASE, PAPER, ROOT / "results/milestone-8-7-isolation-audit.md",
             ROOT / "experiments/run_m9_13_charts.py", Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="Partial 9.13. No global finiteness claim.", axioms=axioms, theorems=proofs,
                negative_controls=len(CLAUSES)+2+len(MODULES),
                environment=load(BASE)["environment"],
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in files})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", required=True, type=Path)
    parser.add_argument("--base", required=True, type=Path)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.prefix.resolve(), args.base.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Progress receipt changed")
    print("Partial 9.13 verified.", len(report["theorems"]), "theorems,",
           report["negative_controls"], "negative controls.")
