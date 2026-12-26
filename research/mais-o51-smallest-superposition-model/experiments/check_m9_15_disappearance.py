"""Audit the milestone 9.15 disappearance theorem and its Lean dependency chain."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_14_count import load, RESULT as BASE, verify as prior
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_15_lean import MODULES

PAPER = ROOT / "formal/milestone-9-15-disappearance.md"
RESULT = ROOT / "certificates/milestone-9-15-disappearance-v1.json"

CLAUSES = [
    "Improves S I l ↔ Improves S (1/I) (l/I)",
    "(hc : Cut S I c) : Cut S (1/I) (c/I)",
    "gain S I z < axisValue S I",
    "Cut S I (max 0 (sSup (quotientSet S I)))",
    "(he : c ≤ l) : MinimumAt ⟨S,I,l⟩ (axisValue S I)",
    "Superposition ⟨S,I,l⟩ ↔ l < c",
    "Winner ⟨S,I,l⟩ z ↔ gain S I z = l",
    "(he : c < l) (z : Config) : Winner ⟨S,I,l⟩ z ↔ axisFamily S I z",
    "|z.w₁*z.w₂| ≤ |y.w₁*y.w₂|",
    "qVal S*(1-d)*r^2*vVal S ≤ scalarLoss S a r b",
    "(qVal S)^2 * (1-Real.sqrt 2/9)/54 * sliceMass r ≤ scalarLoss S a r b",
    "∃ a, axisFamily S I a ∧ configDistSq z a < ε^2",
    "min (1/4) ((qVal S)^2 / (54*vVal S) * (1 - Real.sqrt 2/9))",
    "partFloor S ∈ lowerBounds (participationSet S)",
    "qVal S * S^4 * (1/3 + qVal S/4)",
    "0 < c ↔ ∃ x ∈ participationSet S, x < I",
    "(hc : Cut S 1 c) : trialGain S ≤ c",
    "theorem participation_target : ParticipationTarget :=",
    "(hn : ¬ Coexistence ⟨S,I,c⟩) (hi : I ≤ 1) : c ≤ (I-qVal S)*vVal S/2",
    "theorem strict_cut (h : RayDomain S I) (hc : Cut S I c) : c < axisValue S I",
    "(hc : Cut S I c) (hp : 0 < c) : AtCut S I c",
    "theorem cut_spec (h : RayDomain S I) (hc : Cut S I c) : CutSpec S I c",
    "theorem disappearance_target : DisappearanceTarget :=",
    "Coexistence ⟨S,I,c⟩ ↔ c ∈ quotientSet S I",
    "(ht : (I-qVal S)*vVal S/2 < c) : Coexistence ⟨S,I,c⟩",
    "c = 0 ↔ min I (1/I) ≤ sInf (participationSet S)",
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


def verify(prefix, base, fixed, ratio, bounds, common, isolation, count, logs):
    require(prior(prefix, base, fixed, ratio, bounds, common, isolation, count) == load(BASE), "9.14 prefix mismatch")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    compiler = load(prefix / "MaisO51.WinnerCount/completion.json")["command"][0]
    text = " ".join(" ".join(source(m).read_text(encoding="utf8").split()) for m in MODULES)
    check_clauses(text)
    for clause in CLAUSES:
        reject(check_clauses, text.replace(clause, "True"))
    for old, new in [("↔ l < c", "↔ l ≤ c"), ("x < I", "x ≤ I"),
                     ("c < axisValue S I", "c > axisValue S I"), ("(c/I)", "(c*I)")]:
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
    require(len(axioms) == 51 and len(proofs) == 46, "Unexpected inventory")
    # Check that every copied proof object in the final build matches the audited stage.
    for stage in [prefix, base, fixed, ratio, bounds, common, isolation, count]:
        for record in stage.glob("*/completion.json"):
            module = record.parent.name
            rel = Path("lib", module.replace(".", "/") + ".olean")
            require(sha(stage / rel) == sha(logs / rel), "Changed dependency " + module)
    files = [BASE, PAPER, ROOT / "results/milestone-8-6-disappearance-audit.md",
             source("MaisO51.Targets"), ROOT / "experiments/run_m9_15_lean.py",
             Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="9.15. DisappearanceTarget, including participation and limiting-axis estimate.",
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
    parser.add_argument("--count", required=True, type=Path)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.prefix.resolve(), args.base.resolve(), args.fixed.resolve(), args.ratio.resolve(), args.bounds.resolve(), args.common.resolve(), args.isolation.resolve(), args.count.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Disappearance receipt changed")
    print("9.15 chain verified. Six modules contain", len(report["theorems"]), "theorems,",
           report["negative_controls"], "negative controls.")
