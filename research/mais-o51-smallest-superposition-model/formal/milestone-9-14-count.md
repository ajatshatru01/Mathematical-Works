# Milestone 9.14 — Uniform winner count

**Verified.** For every `p : Parameters` with `Admissible p`, the set
`representatives p` has at most 640 elements and `winners p` has at most
1,284. These are upper bounds. Sharpness is unverified. The proof uses
[9.13](milestone-9-13-isolation.md) and the same definitions as
[Targets](MaisO51/Targets.lean). It proves the two numerical clauses of
`WinnerTarget`. The full master theorem remains unverified.

## Source comparison

The reference is [8.7 §5](../results/milestone-8-7-isolation-audit.md).
The following describes how the Lean statements implement its hypotheses
and conclusions.

1. **Isolated roots.** [Bezout](MaisO51/Bezout.lean) proves
   `bezout_open` over any algebraically closed field for an arbitrary finite
   variable index, one polynomial per variable, and upper bounds on total
   degree. The roots are distinct points. Finiteness is required only
   where the auxiliary polynomial is nonzero. The complement may contain
   components of any dimension. The corollary `bezout_isolated` allows an
   arbitrary set of roots, each isolated by a polynomial nonvanishing
   there and vanishing on all other solutions. For a finite subset one
   sums those polynomials. An infinite set would contain a finite subset
   larger than the product bound. This is algebraic isolation. The
   application uses the stronger input of a finite principal open from
   9.13 and the lift argument below. It needs no general conversion from
   Euclidean isolation to algebraic isolation.
2. **Equations.** [LiftSystems](MaisO51/LiftSystems.lean) encodes the
   [coefficient table](../certificates/milestone-8-7-equations-v1.json)
   after substitution. Its eleven evaluation proofs expand the
   polynomials back to the exact expressions in `StationaryLevel` or
   `affineLocus`. All coefficients are in ℂ, with real parameters cast
   into ℂ for the application. The level coefficient is
   `(1+w)*(1-s)/3-m` in four variables and
   `(1-s)/3+w*rowVariance (1-s)-m` in three. The extra multipliers in
   the ring proofs multiply `z*z⁻¹-1`, which vanishes for `z ≠ 0`.
   The coefficient table is provenance only. Lean checks every identity
   against the chart definitions.
3. **Degree products.** The three degree theorems prove upper bounds in
   equation order E₁, E₂, P₀, Q₀, omitting E₂ for affine. A specialization
   may lower degrees without invalidating the bound. The products agree
   with the [8.7 count](../certificates/milestone-8-7-count-v1.json).

| Chart | Original r, h, k, T | Clearing powers of z | Degree bounds | Product | Lifts | Bound |
|---|---|---|---|---:|---:|---:|
| Common | z, y, b/z, u²/z | 3,2,3,2 | 5,5,6,4 | 600 | 2 | 300 |
| Mixed | z, y, b²/z, u²/z | 3,2,3,2 | 5,4,6,4 | 480 | 4 | 120 |
| Affine | 1/z, y/z, eliminated, u²/z | 2,3,2 | 5,5,4 | 100 | 2 | 50 |

4. **Lifts.** [LiftCount](MaisO51/LiftCount.lean) proves both directions
   of the equations on `x 0 ≠ 0`. The affine point stores the reciprocal
   ratio. Every lifted solution comes from a point on the finite locus
   and a Boolean sign for each square root. This proves finiteness even
   when a square root is zero. The counted subsets require T ≠ 0 and
   additionally k ≠ 0 in mixed. On these subsets the signs are distinct
   and decoding recovers the input point. Thus point-sign pairs inject
   into the finite lifted locus. This avoids any Jacobian or simplicity
   assumption. The subsets may include nonphysical complex points.
5. **Physical coverage.** [WinnerBound](MaisO51/WinnerBound.lean)
   derives the positive ratio and scale from winner coordinates.
   The mixed last corner gives 1−k+1/r−1 ≤ 0, hence k ≥ 1/r > 0.
   Affine E₂ uniquely restores k = 1−(1−s)(T+1−1/r)/2.
   In the reversed common case `count_cover` uses both common row codes
   in the original order. It imposes no ordering on r and no symmetry
   identification at equal importance. Only mixed and affine also use
   the dual parameter triple. Taking images and unions gives
   300 + 2(120 + 50) = 640. The exact physical count from 9.13 and
   `axis_count_le_two` give 2(640 + 2) = 1,284, including axes. The
   simultaneous sign reversal is independent of the artificial lifts.
   Finiteness is supplied by `winning_finiteness`, so the use of
   `Set.ncard` cannot conceal infinite winner sets.

## Proof of the algebraic bound

[Jets](MaisO51/Jets.lean) uses the Nullstellensatz to obtain a monic
relation for each coordinate modulo the ideal of equations when the
zero set is finite. With a quotient basis of size s and m generators,
repeated expansion bounds the dimension of any linear image killing the
kth ideal power by s kᵐ. At a root, translation followed by extraction
of coefficients with each exponent below D is surjective onto a space
of dimension Dⁿ. It kills the power k = nD + 1. Taking
D = s(n+1)ᵐ + 1 rules out n > m for nonempty finite zero sets.

[Deform](MaisO51/Deform.lean) introduces t and deforms equation i by
adding t times its pure power of degree dᵢ. If a polynomial vanishes on
all deformed solutions with t ≠ 0, it vanishes on the target roots at
t = 0. Otherwise adjoining an inverse for its product with the open
condition would produce a nonempty finite zero set with fewer equations
than variables. Point separators times successive powers of t are
therefore independent on the deformed locus by the least nonzero power.
For each exponent outside the degree box, multiply one deformed
equation to obtain that monomial as leading coefficient in t.
Independence of this second family follows by the greatest nonzero
power. It vanishes on the deformed locus, so the two families together
are independent. With M monomials through the largest separator degree,
B of them inside the box, and k = M + 1, the dimension inequality is
k(|S| + M − B) ≤ (k + 1)M. Hence |S| ≤ B ≤ ∏ dᵢ.

## Replay

Run the [9.13 PowerShell sequence](milestone-9-13-isolation.md) in the
problem directory, then continue in that session.

```powershell
$stages += @('--isolation',$run)
$countRun = Invoke-IsolationStage run_m9_14_lean $stages
& $py -B -X utf8 experiments/check_m9_14_count.py @stages --run-dir $countRun
if ($LASTEXITCODE) { throw "Uniform count audit failed" }
```

The [driver](../experiments/run_m9_14_lean.py) builds six modules with
warnings treated as errors. The [checker](../experiments/check_m9_14_count.py)
compares the prior receipt, copied proof objects, compiler commands,
source hashes and full axiom inventories. The
[receipt](../certificates/milestone-9-14-count-v1.json) covers 49 theorems
among 70 declarations and 40 negative controls. These controls exercise
the audit, including an altered winner bound of zero. They do not replace
Lean verification. No numerical tolerances or random inputs occur.
