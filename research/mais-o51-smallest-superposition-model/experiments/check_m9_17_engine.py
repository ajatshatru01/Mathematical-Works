"""Audit the milestone 9.17 algebraic engine and its Lean dependency chain."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_16_phases import load, RESULT as BASE, verify as prior
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_17_lean import MODULES

PAPER = ROOT / "formal/milestone-9-17-engine.md"
RESULT = ROOT / "certificates/milestone-9-17-engine-v2.json"

CLAUSES = [
    "theorem code_adequacy : CodeAdequacy",
    "IsLeast {j : ℕ | j ≤ min f.natDegree g.natDegree ∧ PivotRegular f g j} (GCDMonoid.gcd f g).natDegree",
    "pivotDet f g j ≠ 0 ↔ PivotRegular f g j",
    "(f = 0 ↔ g = 0) ∧ f.degree = g.degree",
    "JetCompatible p a b) : a = b",
    "theorem section_continuous",
    "(∀ t ∈ Ioo a b, 0 < p.eval t) ∨ (∀ t ∈ Ioo a b, p.eval t < 0)",
    "WeakRow S t = closure (OpenRow S t)",
    "∃ y ∈ OpenRow T u, SignMatch (p.eval t) (q.eval y)",
    "SignCovered (insert p F) x y",
    "(x q.leadingCoeff)^2 * (specRow p x).eval t",
    "∃ J : Set R[X], J.Finite ∧ (∀ r ∈ J, r.natDegree < q.natDegree) ∧ Auxiliary p q J",
    "∃ E : Set R, E.Finite ∧ ∀ x y, Agree E x y → SignCovered (specRow '' F) x y",
    "theorem finite_projection (F : Set R[X]) (hf : F.Finite) : Projectable F",
    "∃ t ∈ Ioo (-1 : ℝ) 1, chart t = v",
    "0 < valueAt q x t ∧ evalTerm (Fin.cons (chart t) x) f = valueAt p x t / valueAt q x t",
    "HasFormula (fun x : Env n => ∃ v : ℝ, P (Fin.cons v x))",
    "HasFormula (fun x : Env n => ∀ v : ℝ, P (Fin.cons v x))",
    "theorem quantifier_elimination (f : RingSentence n) : HasFormula (Satisfies f)",
    "(WallRoots F x).Finite",
    "F ⊆ G ∧ G.Finite ∧ E.Finite",
    "(∀ i, Continuous (r i)) ∧ (∀ i, r i o = i.val)",
    "(∀ b, StrictMono (fun i => r i b))",
    "∀ b, Set.range (fun i => r i b) = WallRoots F (a b)",
    "SignMatch ((specRow p (a b)).eval t.val) ((specRow p (a c)).eval u.val)",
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


def verify(prefix, base, fixed, ratio, bounds, common, isolation, count, disappearance, phases, logs):
    require(prior(prefix, base, fixed, ratio, bounds, common, isolation, count, disappearance, phases) == load(BASE), "9.16 prefix mismatch")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    compiler = load(prefix / "MaisO51.WinnerCount/completion.json")["command"][0]
    text = " ".join(" ".join(source(m).read_text(encoding="utf8").split()) for m in MODULES)
    check_clauses(text)
    for clause in CLAUSES:
        reject(check_clauses, text.replace(clause, "True"))
    for old, new in [("j ≤ min", "j < min"), ("pivotDet f g j ≠ 0", "pivotDet f g j = 0"),
                     ("leadingCoeff)^2", "leadingCoeff)^3"), ("StrictMono", "Monotone"),
                     ("∀ v : ℝ, P", "∃ v : ℝ, P")]:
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
    require(len(axioms) == 133 and len(proofs) == 96, "Unexpected inventory")
    # Check that every copied proof object in the final build matches the audited stage.
    for stage in [prefix, base, fixed, ratio, bounds, common, isolation, count, disappearance, phases]:
        for record in stage.glob("*/completion.json"):
            module = record.parent.name
            rel = Path("lib", module.replace(".", "/") + ".olean")
            require(sha(stage / rel) == sha(logs / rel), "Changed dependency " + module)
    files = [BASE, PAPER, ROOT / "results/milestone-8-8-exact-decision-audit.md",
             ROOT / "results/milestone-8-10-master-theorem.md",
             source("MaisO51.Phases"), source("MaisO51.Exact"), source("MaisO51.Targets"), ROOT / "experiments/run_m9_17_lean.py",
             Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="9.17. Algebraic codes, pivot determinants, finite sign projection, continuous lifting and real quantifier elimination.",
                axioms=axioms, theorems=proofs,
                negative_controls=len(CLAUSES)+7+len(MODULES),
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
    parser.add_argument("--count", required=True, type=Path)
    parser.add_argument("--disappearance", required=True, type=Path)
    parser.add_argument("--phases", required=True, type=Path)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.prefix.resolve(), args.base.resolve(), args.fixed.resolve(), args.ratio.resolve(), args.bounds.resolve(), args.common.resolve(), args.isolation.resolve(), args.count.resolve(), args.disappearance.resolve(), args.phases.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Engine receipt changed")
    print("9.17 chain verified. Eighteen modules contain", len(report["theorems"]), "theorems,",
           report["negative_controls"], "negative controls.")
