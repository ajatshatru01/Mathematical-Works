"""Audit the milestone 9.16 physical phase semantics and its Lean dependency chain."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_15_disappearance import load, RESULT as BASE, verify as prior
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_16_lean import MODULES

PAPER = ROOT / "formal/milestone-9-16-phases.md"
RESULT = ROOT / "certificates/milestone-9-16-phases-v1.json"

CLAUSES = [
    "∃ g : Fin f.labels.length → Config, Function.Injective g ∧ (∀ z, Representative p z ↔ ∃ i, g i = z)",
    "theorem phase_exists (hp : Admissible p) : ∃ f, HasPhase p f",
    "f.labels.length = (representatives p).ncard",
    "f.labels.length ≤ 640",
    "f.labels.Perm (xs.map label)",
    "f.firstAxis = true ↔ m = axisValue p.S p.I ∧ p.I ≤ 1",
    "f.secondAxis = true ↔ m = axisValue p.S p.I ∧ 1 ≤ p.I",
    "OrbitTie p ↔ 2 ≤ f.labels.length ∨ (1 ≤ f.labels.length ∧ m = axisValue p.S p.I) ∨ (m = axisValue p.S p.I ∧ p.I = 1)",
    "NonaxisTie p ↔ 2 ≤ f.labels.length",
    "Coexistence p ↔ m = axisValue p.S p.I ∧ 1 ≤ f.labels.length",
    "(f.labels.filter q).length = {z | Representative p z ∧ q (label z) = true}.ncard",
    "f.labels = [] ↔ ∀ z, ¬ Representative p z",
    "(label x).signs j i = 1 ↔ corner x j i = 0",
    "activeCorner x j i = true ↔ (label x).signs j i ≠ 0",
    "(label z).order = signCode ((z.w₁^2)^2-(z.w₁*z.w₂)^2)",
    "RelativeBoundary P p ↔ Admissible p ∧ paramVec p ∈ closure (paramRegion P) ∩ closure (paramRegion (fun r => ¬ P r))",
    "Incident P p x ↔ (paramVec p,coords x) ∈ closure (physicalGraph P)",
    "Incident P ⟨S,I,0⟩ x ↔ ((S,I,(0 : ℝ)),coords x) ∈ closure (physicalGraph P)",
    "SideLimit p right x test ↔ SideSequence p right x test",
    "∀ n, 0 < l n ∧ (if right then p.lam < l n else l n < p.lam) ∧ Representative ⟨p.S,p.I,l n⟩ (y n) ∧ test (y n)",
    "(h : ActivationChange p) : Interface p",
    "SideSequence p true x (fun y => activeCorner y j i = !side)",
    "SideSequence p false x (fun _ => True) ∧ ¬ SideSequence p true x (fun _ => True)",
    "SideSequence p true y (fun _ => True) ∧ ¬ SideSequence p false y (fun _ => True)",
    "Occurs e p ↔ phaseTest p f m c e",
    "∃ b ∈ row.2.1, ∀ r ∈ sector cuts l, b = true ↔ Occurs e ⟨S,I,r⟩",
    "zs.map encodeLabel = row.2.2.map Prod.fst",
    "zs.length = 2*(f.labels.length + AxisCount ⟨S,I,r⟩)",
    "Occurs .tie ⟨S,1,l⟩ ∧ ¬ Occurs .nonaxisTie ⟨S,1,l⟩",
    "theorem diagram_remaining : DiagramTarget ↔ GraphDescription ∧ CodeAdequacy ∧ PointProcedure ∧ RayProcedure",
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


def verify(prefix, base, fixed, ratio, bounds, common, isolation, count, disappearance, logs):
    require(prior(prefix, base, fixed, ratio, bounds, common, isolation, count, disappearance) == load(BASE), "9.15 prefix mismatch")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    compiler = load(prefix / "MaisO51.WinnerCount/completion.json")["command"][0]
    text = " ".join(" ".join(source(m).read_text(encoding="utf8").split()) for m in MODULES)
    check_clauses(text)
    for clause in CLAUSES:
        reject(check_clauses, text.replace(clause, "True"))
    for old, new in [("≤ 640", "≤ 0"), ("2 ≤ f.labels.length", "1 ≤ f.labels.length"),
                     ("¬ SideSequence", "SideSequence"), ("= !side", "= side"),
                     ("∀ r ∈ sector cuts l", "∃ r ∈ sector cuts l")]:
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
    require(len(axioms) == 42 and len(proofs) == 37, "Unexpected inventory")
    # Check that every copied proof object in the final build matches the audited stage.
    for stage in [prefix, base, fixed, ratio, bounds, common, isolation, count, disappearance]:
        for record in stage.glob("*/completion.json"):
            module = record.parent.name
            rel = Path("lib", module.replace(".", "/") + ".olean")
            require(sha(stage / rel) == sha(logs / rel), "Changed dependency " + module)
    files = [BASE, PAPER, ROOT / "results/milestone-8-6-disappearance-audit.md",
             ROOT / "results/milestone-8-10-master-theorem.md",
             source("MaisO51.Phases"), source("MaisO51.Exact"), source("MaisO51.Targets"), ROOT / "experiments/run_m9_16_lean.py",
             Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="9.16. Complete physical phases, boundary and incidence semantics, seven event tests and sector persistence.",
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
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.prefix.resolve(), args.base.resolve(), args.fixed.resolve(), args.ratio.resolve(), args.bounds.resolve(), args.common.resolve(), args.isolation.resolve(), args.count.resolve(), args.disappearance.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Phase receipt changed")
    print("9.16 chain verified. Three modules contain", len(report["theorems"]), "theorems,",
           report["negative_controls"], "negative controls.")
