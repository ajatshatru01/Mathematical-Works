"""Audit the 9.11 sign, bias and ordered-chart proofs with the 9.10 dependency replay."""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_10_sign import RESULT as BASE, verify as verify_sign, inspect_module, scalar
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_11_lean import MODULES911, MODULES910

RESULT = ROOT / "certificates/milestone-9-11-charts-v1.json"
PAPER = ROOT / "formal/milestone-9-11-charts.md"
CLAUSES = [
    "S*(2*residual S a b) + qVal S/t*(conditionalLoss S a b - conditionalLoss S a (b-t)) = 0",
    "bestShift S a < b ∧ b-t < bestShift S a ∧ conditionalLoss S a b < conditionalLoss S a (b-t)",
    "(hv : scalarLoss S a (-t) b ≤ vVal S) : -a < b",
    "(hb : -a < b) (he : BiasBalance S a t b) : 0 < deriv (fun u => scalarLoss S a (-u) b) t",
    "(hb : -a < b) (hd : -a < d) (eb : BiasBalance S a t b) (ed : BiasBalance S a t d) : b = d",
    "muVal S*(1-a+t)",
    "t ≤ b ↔ t ≤ affineCenter S a t",
    "scalarLoss S a (-t) b = ((1-a)^2+t^2)*vVal S",
    "deriv (fun u => scalarLoss S u (-t) b) a",
    "2*a*signalSlope S a t b + t*noiseSlope S a t b",
    "L v = v.1 * signalSlope S a t b - v.2.1 * noiseSlope S a t b",
    "(a*r^2,-(t*r),(a+b)*r-a*r^2)",
    "S*qVal S*h^3/(3*a^2) + qVal S^2*(h^4-u^4)/(12*t*a^2)",
    "scaleOffset S a t (a+b) u + (a*r+1/r)*scaleMass S a t (a+b) u",
    "(hn : b ≤ 0) : 0 < ownSlope S a t b",
    "ownSlope S a t b < 0 ∧ signalSlope S a t b < 0 ∧ 0 < b",
    "ownSlope p.S (z.w₁^2) t z.b₁ + p.I*(t*noiseSlope p.S (z.w₂^2) t z.b₂) + 4*p.lam*t^2 = 0",
    "t*noiseSlope p.S (z.w₁^2) t z.b₁ + p.I*ownSlope p.S (z.w₂^2) t z.b₂ + 4*p.lam*t^2 = 0",
    "z.w₁^2*signalSlope p.S (z.w₁^2) t z.b₁ = p.I*(z.w₂^2*signalSlope p.S (z.w₂^2) t z.b₂)",
    "0 < z.b₁ ∧ 0 < z.b₂ ∧ (|z.w₁| = |z.w₂| → z.b₁ = z.b₂ ∧ p.I = 1)",
    "(p.I-1)*(scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ - scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁) ≤ 0",
    "chartIndices.length = 6 ∧ chartIndices.Nodup",
    "if d < t-c then .mixed else if d < t then .common else .affine",
    "⟨decide (0 ≤ b),decide (0 ≤ b+a),decide (0 ≤ b+ -t),decide (0 ≤ b+a+ -t)⟩",
    "0 < c ∧ c ≤ t ∧ t ≤ a ∧ t^2 = a*c ∧ 0 < b ∧ b < t ∧ 0 < d",
    "rowCode a t b = weakCode .common ∧ rowCode c t d = weakCode k",
    "(t ≤ d → d = affineCenter S c t)",
    "if i.1 then z.w₁^2 < z.w₂^2 ∧ ChartRows",
    "else z.w₂^2 ≤ z.w₁^2 ∧ ChartRows",
    "∃! i, i ∈ chartIndices ∧ InOrderedChart p z i",
    "weakKind c t (t-c) = .common ∧ weakKind c t t = .affine",
    "activeCorner z true 2,activeCorner z true 3",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Missing ordered-chart clause " + clause)


def inspect_sources(texts):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(texts), flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    for old, new in [("b ≤ 0", "b < 0"), ("d < t-c", "d ≤ t-c"), ("d < t then", "d ≤ t then"),
                     ("z.w₁^2 < z.w₂^2", "z.w₁^2 ≤ z.w₂^2"), ("4*p.lam", "2*p.lam"),
                     ("p.I = 1", "p.I ≤ 1"), ("∃! i,", "∃ i,")]:
        reject(check_clauses, clean.replace(old, new))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])


def scaling_checks():
    # Independent integration of the physical loss along the proposed direction.
    counts = [0, 0, 0]
    for S, a, f, k, r in product(map(Q, ['1/5', '1/2', '9/10']), map(Q, ['1/2', '1', '3']),
                                 map(Q, ['0', '-1/4', '-3/4']), map(Q, ['1/2', '1', '2']),
                                 map(Q, ['1', '5/4', '2'])):
        b = f*a
        h = a+b
        t = k*h
        q = 1-S
        u = max(Q(0), h-t)
        mass = S*q*h**3/(3*a*a)+q*q*(h**4-u**4)/(12*t*a*a)
        cost = scalar(S,a*r*r,-t*r,h*r-a*r*r)
        gap = cost-scalar(S,a,-t,b)
        require(mass > 0 and gap == (a*r+1/r-a-1)*mass, "Scaling mismatch")
        counts[int(1+(t>h)-(t<h))] += 1
    return counts


def seam_checks():
    counts = dict(mixed=0, common=0, affine=0)
    for i, j in product(range(1, 6), repeat=2):
        a, c, t = max(i,j)**2, min(i,j)**2, i*j
        require(c <= t <= a and a*c == t*t, "Signal order")
        for v in sorted({Q(t-c,2), Q(t-c), Q(2*t-c,2), Q(t), Q(t+1)}):
            if not v:
                continue
            code = "".join("+" if x >= 0 else "-" for x in (v,v+c,v-t,v+c-t))
            k = "mixed" if v < t-c else "common" if v < t else "affine"
            require(code == dict(mixed="++--",common="++-+",affine="++++")[k], "Wrong seam")
            require(i != j or k != "mixed", "Empty mixed chart")
            counts[k] += 1
    return counts


def verify(logs):
    base = verify_sign(logs)
    require(base == load(BASE), "9.10 receipt mismatch")
    compiler = load(logs / MODULES910[-1] / "completion.json")["command"][0]
    texts = [source(name).read_text(encoding="utf8") for name in MODULES911]
    inspect_sources(texts)
    inspected, proofs = {}, []
    modules = base["modules"].copy()
    for i, (name, text) in enumerate(zip(MODULES911, texts), 1):
        folder = logs / name
        meta = load(folder / "completion.json")
        path = source(name)
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        modules[name] = sha(path)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["index"] == i and meta["total"] == len(MODULES911) and
                meta["source_sha256"] == modules[name] and target.is_file() and
                meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                    "-DwarningAsError=true", "-o", str(target), str(path)],
                "Invalid compilation record for " + name)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
        audit, theorems = inspect_module(text, (folder / "stdout.log").read_text(encoding="utf8"))
        inspected.update(audit)
        proofs.extend(theorems)
    require(len(inspected) == 51 and len(proofs) == 34, "Unexpected declaration count")
    inputs = [BASE, PAPER, ROOT / "formal/milestone-9-1-baseline.md",
              ROOT / "results/milestone-8-10-master-theorem.md",
              ROOT / "results/scalar-reduction-theorems.md",
              ROOT / "results/opposite-global-bias-positivity.md",
              ROOT / "results/unequal-importance-antipodal-exclusion.md",
              ROOT / "results/algorithmic-coverage-audit.md",
              ROOT / "experiments/run_m9_11_lean.py", Path(__file__).resolve()]
    return dict(scope="Live stationary interference derivative, strict bias positivity, equal magnitudes and six ordered charts.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + MODULES911),
                modules=modules, axioms=inspected, theorems=proofs,
                scaling=scaling_checks(), seams=seam_checks(),
                negative_controls=len(CLAUSES)+10+len(MODULES911),
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Ordered charts receipt differs from build")
    print("9.10 replayed. Ordered charts verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
