"""Check the fresh Lean certificate proofs, their assumptions and the 9.2 replay."""
import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path
import re

from check_m9_2_spec import RESULT as BASE, load, reject, require, verify as verify_spec
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_9_lean import MODULES99

RESULT = ROOT / "certificates/milestone-9-9-certificates-v1.json"
PAPER = ROOT / "formal/milestone-9-9-certificates.md"
CLAUSES = [
    "Encloses (termBounds b f) (evalTerm x f)",
    "(netFloor t : ℝ) ≤ evalNet b x t",
    "InBox (lowerChild b i q) x ∨ InBox (upperChild b i q) x",
    "if strict then decide (0 < l) else decide (0 ≤ l)",
    "treeCheck strict f (lowerChild b i q) a && treeCheck strict f (upperChild b i q) d",
    "∀ x, InBox b x → evalTerm x (f j) = evalNet b x t",
    "orderedBox b = true ∧ treeCheck strict f b t = true ∧ TreeIdentity f b t",
    "(∃ y, InBox b y) ∧ ∀ y, InBox b y → ∃ j, signGoal strict (evalTerm y (f j))",
    "(bad : ∀ j, evalTerm x (f j) ≤ 0) : False",
    "(hd : 0 < d) (he : q = d*p)",
    "0 < r ∧ r ≤ 1 ∧ 0 < u ∧ u ≤ 1 ∧ 0 < v ∧ v ≤ 1 ∧ s = r*u ∧ t = r*u*v",
    "0 ≤ u ∧ u < 1 ∧ q = x*y*(1+u)",
    "0 ≤ d.rate ∧ d.rate < 1 ∧ ∀ i, 0 < d.radius i ∧ 0 ≤ d.err i",
    "(∀ j, 0 ≤ d.bound i j) ∧ (∑ j, d.bound i j) ≤ d.rate",
    "d.err i + (∑ j, d.bound i j * d.radius j) < d.radius i",
    "Icc (centerVec d - radiusVec d) (centerVec d + radiusVec d)",
    "HasFDerivAt (fun y => G y i) (L x) x ∧ ∀ j, |L x (Pi.single j 1)| ≤ (d.bound i j : ℝ)",
    "∀ i, |G (centerVec d) i - centerVec d i| ≤ (d.err i : ℝ)",
    "|G x i - G y i| ≤ ∑ j, (d.bound i j : ℝ) * |x j - y j|",
    "∃! x, x ∈ rootBox d ∧ G x = x",
    "x - W (F x)",
    "newtonStep F W x = x ↔ F x = 0",
    "(h : ∃! z, z ∈ s ∧ F z = 0) (hst : t ⊆ s)",
    "0 < den ∧ 0 ≤ u ∧ -num.1 ≤ u*den ∧ num.2 ≤ u*den",
    "v * evalTerm x r.2 = evalTerm x r.1",
    "∀ j, FractionIdentity x (r.entry i j) (L x (Pi.single j 1))",
    "(hw : Function.Injective W) (ok : intervalRootCheck d r = true) (he : RootIdentities d r (newtonStep F W))",
    "(∃! x, x ∈ rootBox d ∧ F x = 0) ∧ ∀ x ∈ rootBox d, F x = 0 → ∀ i, |x i - centerVec d i| < radiusVec d i",
    "∃ v, Represents sqrtCode v",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Missing certificate clause " + clause)


def inspect_sources(texts):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(texts), flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("d.rate < 1", "d.rate ≤ 1"))
    reject(check_clauses, clean.replace("0 < den", "0 ≤ den"))
    reject(check_clauses, clean.replace("&& treeCheck strict f (upperChild", "|| treeCheck strict f (upperChild"))
    reject(check_clauses, clean.replace("Function.Injective W", "True"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])


def exact_tests():
    # Independent rational checks of the Lean examples and the residual substitution.
    unit = [Fraction(i, 8) for i in range(9)]
    for t in unit:
        x = 2*t-1
        require((1-2*x if x <= 0 else 1+2*x) > 0, "Gap at split")
        require(3*(1-t)**2+2*t*(1-t)+3*t**2 == x*x+2, "Incorrect control net")
    for a, b, c in product(unit[1:], repeat=3):
        r, s, t = sorted([a, b, c], reverse=True)
        u, v = s/r, t/s
        require(0 < u <= 1 and 0 < v <= 1 and r*u == s and r*u*v == t, "Distance chart")
    center, radius = Fraction(3, 2), Fraction(1, 2)
    error = abs(center**2-2)/3
    rate = max(abs(1-2*x/3) for x in [center-radius, center+radius])
    require(rate == Fraction(1, 3) and error == Fraction(1, 12) and
            error+rate*radius == Fraction(1, 4) < radius, "Self-map arithmetic")
    return dict(net_points=len(unit), ordered_triples=(len(unit)-1)**3,
                rate=str(rate), error=str(error), image_radius=str(error+rate*radius))


def inspect_module(text, output):
    names = declarations(text)
    proofs = re.findall(r"^theorem (\w+)", text, re.M)
    require(names == re.findall(r"^#print axioms (\w+)$", text, re.M), "Inventory mismatch")
    full = ["MaisO51." + name for name in names]
    reject(audit_output, "\n".join(output.splitlines()[1:]), full)
    return audit_output(output, full), ["MaisO51." + name for name in proofs]


def verify(logs):
    base = verify_spec(logs)
    require(base == load(BASE), "9.2 receipt mismatch")
    compiler = load(logs / "Audit92" / "completion.json")["command"][0]
    texts = [source(name).read_text(encoding="utf8") for name in MODULES99]
    inspect_sources(texts)
    inspected, proofs = {}, []
    modules = base["modules"].copy()
    for i, (name, text) in enumerate(zip(MODULES99, texts), 1):
        folder = logs / name
        meta = load(folder / "completion.json")
        path = source(name)
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        modules[name] = sha(path)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["index"] == i and meta["total"] == len(MODULES99) and
                meta["source_sha256"] == modules[name] and target.is_file() and
                meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                    "-DwarningAsError=true", "-o", str(target), str(path)],
                "Invalid compilation record for " + name)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
        audit, theorems = inspect_module(text, (folder / "stdout.log").read_text(encoding="utf8"))
        inspected.update(audit)
        proofs.extend(theorems)
    require(len(inspected) == 95 and len(proofs) == 49, "Unexpected declaration count")
    inputs = [BASE, PAPER, ROOT / "formal/milestone-9-1-baseline.md",
              ROOT / "results/milestone-4-sign-exclusion.md",
              ROOT / "experiments/check_positive_residual.py",
              ROOT / "experiments/check_symmetric_threshold_band.py",
              ROOT / "experiments/check_unequal_internal_exchange.py",
              ROOT / "solver/interval_stationary_replay.py",
              ROOT / "experiments/reconcile_independent_fixed_roots.py",
              ROOT / "experiments/run_m9_9_lean.py", Path(__file__).resolve()]
    return dict(scope="Soundness of sign covers, rational enclosures and local root certificates.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + MODULES99),
                modules=modules, axioms=inspected, theorems=proofs, examples=exact_tests(),
                negative_controls=len(CLAUSES)+7+len(MODULES99),
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Certificate receipt differs from build")
    print("9.2 replayed. Certificate soundness verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
