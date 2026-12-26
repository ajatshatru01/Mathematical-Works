"""Audit the direct sign-exclusion proof and the fresh 9.8 dependency build."""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

from check_m9_2_spec import load, reject, require
from check_m9_8_stationarity import RESULT as BASE, verify as verify_systems, inspect_module
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_10_lean import MODULES910, MODULES98

RESULT = ROOT / "certificates/milestone-9-10-sign-v1.json"
PAPER = ROOT / "formal/milestone-9-10-sign.md"
CLAUSES = [
    "12*a^2*t*(scalarLoss S a t b - vVal S) = qVal S^2 *",
    "3*x*a^2 + 3*y^2*z + y*z^2*((z-2)^2+2) + z^3*((z-3/2)^2+3/4)",
    "12*t*(scalarLoss S a t b - vVal S) = q *",
    "(hb : b ≤ -a) : vVal S < scalarLoss S a t b",
    "scalarLoss S a t b = ((1-a)^2+t^2)*vVal S + (b+(a+t-1)*muVal S)^2",
    "qVal S * (a+1) / (2*a^2)",
    "residual S a b = b+(a-1)*muVal S + S*relu (-b) + bend S a * relu (-b)^2",
    "S*relu (-b)^2 - 2/3*bend S a*relu (-b)^3",
    "0 ≤ residual S a b + residual S a d ∧ (b < 0 → 0 < residual S a b + residual S a d)",
    "0 ≤ residual S a (b-u) + residual S a (d+u)",
    "conditionalLoss S a (b-u) ≤ conditionalLoss S a (d+u)",
    "b < 0 → conditionalLoss S a (b-u) < conditionalLoss S a (d+u)",
    "scalarLoss S a t b = S*conditionalLoss S a b + qVal S/t *",
    "∀ r, scalarLoss S a t b ≤ scalarLoss S a t r",
    "S*(2*residual S a b) + qVal S/t*(conditionalLoss S a (b+t) - conditionalLoss S a b) = 0",
    "∃ d, b < d ∧ bestShift S a ≤ d ∧ d < b+t ∧ conditionalLoss S a d = conditionalLoss S a b",
    "∃ d, scalarLoss S a (-t) d ≤ scalarLoss S a t b ∧ (b < 0 → scalarLoss S a (-t) d < scalarLoss S a t b)",
    "(hl : loss p z ≤ axisValue p.S p.I) : scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ + scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ < vVal p.S",
    "BiasMin p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ ∧ BiasMin p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂",
    "vVal p.S ≤ scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ + scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂",
    "∃ b d, loss p ⟨z.w₁,-z.w₂,b,d⟩ < loss p z",
    "theorem winner_sign (hp : Admissible p) (hw : Winner p z) (hz : ¬ Axis z) : z.w₁ * z.w₂ < 0",
    "∃ d, b < d ∧ d < b+t ∧ scalarLoss S a (-t) d < scalarLoss S a t b",
]


def check_clauses(text):
    for clause in CLAUSES:
        require(clause in text, "Missing sign exclusion clause " + clause)


def inspect_sources(texts):
    clean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(texts), flags=re.S).split())
    check_clauses(clean)
    for clause in CLAUSES:
        reject(check_clauses, clean.replace(clause, "True"))
    reject(check_clauses, clean.replace("qVal S^2 * (3*x", "qVal S * (3*x"))
    reject(check_clauses, clean.replace("d < b+t", "d ≤ b+t"))
    reject(check_clauses, clean.replace("b < 0 →", "b ≤ 0 →"))
    reject(check_clauses, clean.replace("(hw : Winner p z)", "(hi : p.I = 1) (hw : Winner p z)"))
    reject(check_clauses, clean.replace("⟨z.w₁,-z.w₂,b,d⟩", "⟨-z.w₁,-z.w₂,b,d⟩"))
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [sorryAx]", ["test"])
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])


def conditional(S, a, s):
    # Direct integration over X, splitting its continuous part at the ReLU kink.
    k = min(Q(1), max(Q(0), -s/a))
    slope = 1-a
    integral = (k**3/3 + slope**2*(1-k**3)/3
                - slope*s*(1-k*k) + s*s*(1-k))
    return S*max(s, Q(0))**2 + (1-S)*integral


def scalar(S, a, t, b):
    # Simpson is exact on the three cubic-or-lower pieces of conditional.
    edges = sorted({Q(0), Q(1)} | {y for y in (-b/t, (-a-b)/t) if 0 < y < 1})
    def h(y):
        return conditional(S, a, b+t*y)
    integral = sum((r-l)*(h(l)+4*h((l+r)/2)+h(r))/6 for l, r in zip(edges, edges[1:]))
    return S*h(0)+(1-S)*integral


def barrier_tests():
    counts = dict(dead=0, corner=0, edge=0)
    for S, a, t in product([Q(1,5), Q(1,2), Q(4,5), Q(19,20)],
                           map(Q, ['1/4', '1', '2', '5']), map(Q, ['1/8', '1', '2', '4'])):
        q = 1-S
        for b in sorted({-a-t-1, -a-t, -a-t/2, -a, -max(a,t), -a-Q(1,3)}):
            gap = scalar(S,a,t,b) - (q/3-q*q/4)
            require(gap > 0, "Nonpositive barrier")
            x, y, z = -(a+b), -(t+b), a+t+b
            if z <= 0:
                require(gap == q*q/4, "Dead formula")
                counts["dead"] += 1
            if z >= 0 and y >= 0:
                p = 3*x*a*a + 3*y*y*z + y*z*z*((z-2)**2+2) + z**3*((z-Q(3,2))**2+Q(3,4))
                require(12*a*a*t*gap == q*q*p, "Corner formula")
                counts["corner"] += 1
            if y <= 0:
                u = -y
                p = a**3+(4*u-3)*a*a+(6*u*u-8*u+3)*a+3*u-6*u*u
                require(12*t*gap == q*(3*q*x+4*u**3+q*p), "Edge formula")
                counts["edge"] += 1
    gap = scalar(Q(1,2),Q(2),Q(2),Q(-3))-Q(5,48)
    require(12*4*2*gap*2 == Q(19,2) != 19, "Old T38 identity")
    return counts


def reflection_tests():
    # Each tuple gives two shifts of exactly equal conditional loss.
    pairs = [(Q(5,8), Q(1), Q(-1,2), Q(1,4))]
    for x, y in product([Q(1,3), Q(1,2), Q(3,4)], [Q(0), Q(1,4)]):
        k = x*x+x*y+y*y
        a = (3-k)/(3-3*(x+y)+k)
        for S in [Q(1,2), Q(9,10)]:
            pairs.append((S, a, -a*x, -a*y))
    count = 0
    for S, a, b, d in pairs:
        require(-a < b < 0 and b < d and conditional(S,a,b) == conditional(S,a,d), "Endpoints")
        for w in [Q(1,32), a+b, 2*a]:
            t = d-b+w
            require(conditional(S,a,b-w) < conditional(S,a,d+w), "Endpoint comparison")
            require(scalar(S,a,-t,d) < scalar(S,a,t,b), "Window comparison")
            count += 1
    # Entirely affine windows can have equal costs.
    S, a, b, d, t = map(Q, ['1/2', '1/2', '1/16', '3/16', '5/32'])
    require(scalar(S,a,-t,d) == scalar(S,a,t,b), "False strictness in affine case")
    return dict(strict_windows=count, affine_equalities=1)


def verify(logs):
    base = verify_systems(logs)
    require(base == load(BASE), "9.8 receipt mismatch")
    compiler = load(logs / MODULES98[-1] / "completion.json")["command"][0]
    texts = [source(name).read_text(encoding="utf8") for name in MODULES910]
    inspect_sources(texts)
    inspected, proofs = {}, []
    modules = base["modules"].copy()
    for i, (name, text) in enumerate(zip(MODULES910, texts), 1):
        folder = logs / name
        meta = load(folder / "completion.json")
        path = source(name)
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        modules[name] = sha(path)
        require(meta["exit_code"] == 0 and "reused_from" not in meta and
                meta["index"] == i and meta["total"] == len(MODULES910) and
                meta["source_sha256"] == modules[name] and target.is_file() and
                meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                    "-DwarningAsError=true", "-o", str(target), str(path)],
                "Invalid compilation record for " + name)
        require(not (folder / "stderr.log").read_bytes(), "Compiler diagnostics")
        audit, theorems = inspect_module(text, (folder / "stdout.log").read_text(encoding="utf8"))
        inspected.update(audit)
        proofs.extend(theorems)
    require(len(inspected) == 28 and len(proofs) == 25, "Unexpected declaration count")
    inputs = [BASE, PAPER, ROOT / "formal/milestone-9-1-baseline.md",
              ROOT / "results/milestone-8-10-master-theorem.md",
              ROOT / "results/milestone-8-2-lemmas.md",
              ROOT / "results/milestone-4-sign-exclusion.md",
              ROOT / "results/milestone-5-unequal-participation.md",
              ROOT / "experiments/run_m9_10_lean.py", Path(__file__).resolve()]
    return dict(scope="Direct exclusion of positive interference for all off-axis winners.",
                environment=dict(base["environment"], jobs=base["environment"]["jobs"] + MODULES910),
                modules=modules, axioms=inspected, theorems=proofs,
                barrier=barrier_tests(), reflection=reflection_tests(),
                negative_controls=len(CLAUSES)+8+len(MODULES910),
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in inputs})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Sign exclusion receipt differs from build")
    print("9.8 replayed. Positive-sign exclusion verified.", len(report["axioms"]),
          "declarations,", len(report["theorems"]), "theorems,",
          report["negative_controls"], "negative controls passed.")
