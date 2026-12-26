"""Check a fresh probability build, its theorem inventory, and its axiom transcript."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from run_m9_2_lean import LAKE, RECEIPT, ROOT, audit_output, declarations, save, sha, source
from run_m9_3_lean import JOBS, PROOF, SPEC

RESULT = ROOT / "certificates/milestone-9-3-probability-v1.json"
PAPER = ROOT / "formal/milestone-9-3-probability.md"

# These are source regression checks. Lean checks the proofs of the statements.
CLAUSES = [
    "theorem probability_target : ProbabilityTarget := by",
    "inputLaw S {0} = ENNReal.ofReal S",
    "(n : ℕ) (hn : n ≠ 0)",
    "(∫ x, x ^ n ∂inputLaw S) = qVal S / (n + 1 : ℝ)",
    "(∫ x, x ^ (0 : ℕ) ∂inputLaw S) ≠ qVal S / (0 + 1 : ℝ)",
    "IndepFun Prod.fst Prod.snd (jointLaw S)",
    "P.map (fun ω => (X ω, Y ω)) = jointLaw S",
    "Integrable (fun ω => reconstruction p.I z (X ω, Y ω)) P ∧",
    "(∫ ω, reconstruction p.I z (X ω, Y ω) ∂P) + penalty p.lam z = loss p z",
    "∫ x, ∫ y, f (x, y) ∂inputLaw S ∂inputLaw S",
    "∫ y, ∫ x, f (x, y) ∂inputLaw S ∂inputLaw S",
    "S ^ 2 * f (0, 0)",
    "S * qVal S * (∫ y in Icc (0 : ℝ) 1, f (0, y))",
    "S * qVal S * (∫ x in Icc (0 : ℝ) 1, f (x, 0))",
    "qVal S ^ 2 * (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, f (x, y))",
]


def check_clauses(text):
    for token in CLAUSES:
        require(token in text, "Missing probability clause " + token)


def inspect_proof(text, transcript):
    names = declarations(text)
    require(len(set(names)) == len(names) == 24 and
            names == re.findall(r"^theorem (\w+)", text, re.M) ==
            re.findall(r"^#print axioms (\w+)$", text, re.M), "Theorem inventory mismatch")
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S).split())
    for token in CLAUSES:
        reject(check_clauses, clean.replace(token, "True"))
    reject(check_clauses, clean.replace("S ^ 2 * f (0, 0)", "S * f (0, 0)"))
    reject(declarations, "theorem false_claim : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])
    check_clauses(clean)
    full = ["MaisO51." + n for n in names]
    reject(audit_output, "\n".join(transcript.splitlines()[1:]), full)
    return audit_output(transcript, full)


def verify(logs):
    spec = load(SPEC)
    env = load(logs / "environment.json")
    require(env == dict(jobs=JOBS, lean=spec["environment"]["lean"],
                        mathlib=spec["environment"]["mathlib"]), "Build environment mismatch")
    require(load(logs / "completion.json")["exit_code"] == 0, "Failed Lake invocation")
    for name, digest in spec["source_sha256"].items():
        require(sha(ROOT / name) == digest, "Changed baseline input " + name)
    for name, digest in load(RECEIPT)["shared_project_sha256"].items():
        require(sha(LAKE / name) == digest, "Changed Lake input " + name)
    modules = {}
    for i, mod in enumerate(JOBS, 1):
        folder = logs / mod
        record = load(folder / "completion.json")
        target = logs / "lib" / (mod.replace(".", "/") + ".olean")
        modules[mod] = sha(source(mod))
        if mod != PROOF:
            require(modules[mod] == spec["modules"][mod], "Changed local import " + mod)
        require(record["exit_code"] == 0 and "reused_from" not in record and
                record["index"] == i and record["total"] == len(JOBS) and
                record["source_sha256"] == modules[mod] and target.is_file() and
                record["command"][-4:] == ["-DwarningAsError=true", "-o", str(target), str(source(mod))],
                "Invalid compilation record for " + mod)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics for " + mod)
    transcript = (logs / PROOF / "stdout.log").read_text(encoding="utf8")
    inspected = inspect_proof(source(PROOF).read_text(encoding="utf8"), transcript)
    inputs = [SPEC, PAPER, ROOT / "experiments/run_m9_3_lean.py", Path(__file__).resolve()]
    return dict(scope="ProbabilityTarget, independence, transfer, moments and integration only.",
                environment=env, modules=modules, axioms=inspected, negative_controls=len(CLAUSES)+5,
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Probability receipt differs from build")
    print("ProbabilityTarget verified.", len(report["axioms"]), "theorems inspected,",
          report["negative_controls"], "negative controls passed.")
