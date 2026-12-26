"""Audit a fresh Milestone 9.2 build and compare it with the specification receipt."""
import argparse
from pathlib import Path
import json
import re

from run_m9_2_lean import (ROOT, LAKE, MODULES, RECEIPT, declarations, source, audit_output, sha, save)

PAPER = ROOT / "formal/milestone-9-2-specification.md"
RESULT = ROOT / "certificates/milestone-9-2-spec-v1.json"
MASTER = ROOT / "results/milestone-8-10-master-theorem.md"


def load(path):
    return json.loads(path.read_bytes())


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("Accepted altered input for "+fn.__name__)


# Textual regressions supplement the kernel tests and the mathematical correspondence review.
REQUIRED = {
    "Model": ["0 < S ∧ S < 1 ∧ 0 < I", "RayDomain p.S p.I ∧ 0 < p.lam",
              "ENNReal.ofReal S • Measure.dirac (0 : ℝ)",
              "ENNReal.ofReal (qVal S) • (volume.restrict (Set.Icc (0 : ℝ) 1))",
              "(inputLaw S).prod (inputLaw S)", "firstError z xy + I * secondError z xy",
              "2 * lam * z.w₁ ^ 2 * z.w₂ ^ 2", "∀ y : Config, loss p z ≤ loss p y",
              "¬ ∃ z, Winner p z ∧ Axis z", "0 ≤ c ∧ ∀ l : ℝ, 0 < l → (Improves S I l ↔ l < c)"],
    "Phases": ["xs.Nodup", "∀ z, z ∈ xs ↔ Representative p z",
               "Admissible p ∧ Approaches P p ∧ Approaches (fun r => ¬ P r) p",
               "∀ ε : ℝ, 0 < ε → ∃ l : ℝ, ∃ y : Config",
               "0 < l ∧ (if right then p.lam < l else l < p.lam)",
               "SideLimit p true x (fun y => activeCorner y j i = !side)"],
    "Exact": ["∀ y, rootOf c y → y = x", "IsAlgebraic ℚ x ↔ ∃ c : AlgCode, Represents c x",
              "∃ f : Formula n, ∀ x, Holds x f ↔ P x",
              "Computable solve", "Computable partition", "∀ z, z ∈ zs ↔ Winner p z",
              "row.2 = formulaCode f", "ContinuousOn (fun l => coords (g l)) U",
              "∀ z, z ∈ branches.map (fun g => g r) ↔ Winner ⟨S,I,r⟩ z",
              "0 < c → Cut S I c → c ∈ cuts", "∃! r, r ∈ samples ∧ l ∈ sector cuts r"],
    "Targets": ["IsProbabilityMeasure (jointLaw S)", "Integrable (reconstruction I z)",
                "IsCompact (coords '' {z | loss p z ≤ axisValue p.S p.I})",
                "∀ u, Selected p u ↔ MinimumAt p u", "∃! m, MinimumAt p m",
                "(winners p).Finite", "z.w₁ * z.w₂ < 0", "0 < z.b₁ ∧ 0 < z.b₂",
                "(representatives p).ncard ≤ 640", "(winners p).ncard ≤ 1284",
                "Cut S I c ∧ c < axisValue S I", "0 < c → AtCut S I c",
                "(∃! c, Cut S I c)", "c ≤ (I - qVal S)*vVal S/2",
                "GraphDescription ∧ CodeAdequacy ∧ PointProcedure ∧ RayProcedure",
                "ProbabilityTarget ∧ SymmetryTarget ∧ AttainmentTarget ∧ WinnerTarget ∧ DisappearanceTarget ∧ DiagramTarget"],
}


def clauses(name, src):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S).split())
    for token in REQUIRED[name]:
        require(token in clean, "Missing clause in "+name+": "+token)


def verify(logs):
    base = load(RECEIPT)
    env = load(logs / "environment.json")
    require(env["jobs"] == MODULES and env["reuse"] is None, "Full fresh build required")
    require(load(logs / "completion.json")["exit_code"] == 0, "Lake failed")
    require(env["mathlib"] == base["environment"]["mathlib"], "Wrong Mathlib")
    require(env["lean"] == base["environment"]["lean"], "Wrong compiler")
    for path, digest in base["shared_project_sha256"].items():
        require(sha(LAKE / path) == digest, "Changed "+path)
    require(sha(source("MaisO51")) == base["environment"]["source_sha256"], "9.1 changed")
    require(sha(MASTER) == base["source_sha256"][MASTER.relative_to(ROOT).as_posix()], "Target changed")
    require(sha(ROOT / "PROBLEM.md") == base["source_sha256"]["PROBLEM.md"], "Question changed")
    names, proofs, sources = [], [], {}
    tests = 0
    for mod in MODULES:
        directory = logs / mod
        meta = load(directory / "completion.json")
        path = logs / "Audit92.lean" if mod == "Audit92" else source(mod)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["source_sha256"] == sha(path) and "-DwarningAsError=true" in meta["command"], mod)
        require((logs / "lib" / (mod.replace(".", "/")+".olean")).is_file(), "Missing object")
        require(not (directory / "stderr.log").read_bytes(), "Compiler diagnostics")
        if mod == "Audit92":
            break
        sources[mod] = sha(path)
        if mod == "MaisO51":
            continue
        text = path.read_text(encoding="utf8")
        short = mod.split(".")[-1]
        if short in REQUIRED:
            clauses(short, text)
            for term in REQUIRED[short]:
                normalized = " ".join(text.split())
                reject(clauses, short, normalized.replace(term, "True"))
                tests += 1
        names.extend("MaisO51."+n for n in declarations(text))
        proofs.extend("MaisO51."+n for n in re.findall(r"^theorem (\w+)", text, re.M))
    require(len(names) == len(set(names)) and len(proofs) == 15, "Wrong proof inventory")
    require("MaisO51.MasterStatement" in names and "MaisO51.MasterStatement" not in proofs, "Scope")
    transcript = (logs / "Audit92/stdout.log").read_text(encoding="utf8")
    reject(audit_output, transcript, names[:-1])
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [proofOracle]", ["test"])
    reject(declarations, "theorem fake : False := by sorry")
    inspected = audit_output(transcript, names)
    require(load(logs / "audit.json") == dict(axioms=inspected, sources=sources, reused=[]), "Audit mismatch")
    paths = [PAPER, ROOT / "PROBLEM.md", MASTER, RECEIPT, Path(__file__).resolve(),
             ROOT / "experiments/run_m9_2_lean.py", ROOT / "experiments/run_m9_1_lean.py",
             ROOT / "solver/run_instrumented.py"]
    for ref in re.findall(r"\]\(([^)]+)\)", PAPER.read_text(encoding="utf8")):
        target = (PAPER.parent / ref).resolve()
        require(target.is_relative_to(ROOT) and (target == RESULT or target.is_file()), ref)
        if target != RESULT:
            paths.append(target)
    return dict(scope="Definitions and regression theorems only. MasterStatement remains unproved.",
                environment=env, modules=sources, axioms=inspected, theorems=proofs,
                negative_controls=tests+4, clauses=REQUIRED,
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in paths})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    result = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, result)
    require(result == load(RESULT), "Receipt differs from build")
    print(len(result["axioms"]), "declarations,", len(result["theorems"]),
          "theorems,", result["negative_controls"], "negative controls passed.")
