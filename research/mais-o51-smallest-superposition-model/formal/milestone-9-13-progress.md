# 9.13 — Scale equations and nine complex contradictions

**Partial.** The results below refer to sections 1 through 4 of the
[isolation audit](../results/milestone-8-7-isolation-audit.md).
The global finiteness conclusion remains unverified in Lean.

## Verified statements

[Isolation.lean](MaisO51/Isolation.lean) uses the original unrestricted
physical loss, $0<S<1$, $I,\lambda>0$ and the selected level $m$ of
[9.12](milestone-9-12-selection.md).

* `level_bounds` uses both axis comparisons, including equality, to
  obtain $(1+I)q/3-m>q/3$ and $q/3+Iv-m>Iv$. Here $q=1-S$ and
  $v=q/3-q^2/4$. The result applies to the feature order supplied.
* `winner_scale_coordinates` sends every positive-first-weight off-axis
  winner to $t=-w_1w_2>0$, $T=1/t$, $r=w_1^2/t>0$,
  $h=1-b_1/t$, $k=1-b_2/t$. `scalePoint` reconstructs the physical
  tuple. No weaker-row code or order restriction is imposed.
* `normalizedOutput` is $(xX-Y+1-h)_+$. `rowA` integrates its square,
  `rowB` integrates twice its product with $X$. `scaled_row` proves
  $T^2 F=qT^2/3-TB+A$ from the joint expectation for every $T>0$.
  `scale_identity` applies this twice with signals $r,1/r$ and subtracts
  the level. It keeps the penalty $2\lambda$ after scaling.
* `scale_stationary` holds at any winning `scalePoint`. The scaled
  difference vanishes there and is nonnegative locally since $T>0$.
  Differentiating in $T$ gives $Q_0=0$. `relaxed_level` combines this
  with the zero value to give $P_0=0$. Both biases remain in the moments.
* `finite_bias` handles any cubic over the complex numbers with nonzero
  quadratic coefficient by evaluating at $0,1,-1$. `common_fiber`
  specializes to the displayed common equation, including $T=-x$.
  The source uses $x>0$. `mixed_fiber` permits arbitrary lower
  coefficients and leading coefficient $1-S$. These prove finiteness
  of bias choices **with ratio and scale both fixed**.
* `UnaryTests` encodes finite Boolean combinations of univariate
  polynomial zero tests using complement and intersection.
  `finite_or_cofinite` proves the dichotomy by induction.
  `projection_finite` additionally requires that the set does not
  contain every sufficiently large natural number.
* `isolated_over_ratio` takes a continuous ratio on a T1 space, a locus,
  a nonzero ratio point, finite nonzero ratio image and finite fiber at
  that point. It constructs an open neighborhood meeting the locus only
  there. The whole zero-ratio fiber can be infinite. No nonsingularity
  hypothesis occurs. This applies to complex affine space once the
  projection and fiber hypotheses are supplied.

[Escape.lean](MaisO51/Escape.lean) follows the stored order of the
[version 2 forms](../certificates/milestone-8-7-escape-v2.json).
All amplitudes are complex. The implications assume the indicated
leading equations vanish. Unused equations remain in each statement
to allow direct comparison with all 35 source forms.

| Theorems | Pattern | Contradiction |
| --- | --- | --- |
| 1, 2, 5, 6 | Common or mixed linear and boundary | $d=(1-s)/3\ne0$ and $C\ne d$. Subtracting $UQ/2$ gives $U=1$, then $C=d$. |
| 3, 7 | Large scale | $P+HE/3-4UQ/3=5CU^2/3$ with $CU\ne0$. |
| 4 | Small scale | $P+HE/4=-s(1-s)H^3/12$ with $s\ne0,1$ and $H\ne0$. |
| 8 | Mixed cancellation | $3P+HE+wKF-2UQ$ forces $U=-1/2$ since $H\ne0$. The bias equations with $K\ne0$ force $H=6s/(s-1)$ and $K=(1-s)/2$. Only then does `mixed_positive` use $0<s<1,w>0$ real to rule out $H^4+6wK^2=0$. |
| 9 | Affine | The same linear argument uses $d=-(3s^2w-2sw-w)/12=wv\ne0$ and $C\ne d$. |

## Open proof obligations

1. Identify the normalized moment continuations on the three chart
   types, derive the bias equations and handle affine centering and
   feature reordering. Connect these to the cleared complex locus.
2. Prove the elimination step yielding `UnaryTests` for the ratio and
   scale projections. Prove that unbounded complex scales at fixed
   positive ratio contradict the moment equation.
3. Extract nonzero amplitudes from arbitrary escaping sequences, including
   zero coordinates, and certify the exhaustive support enumeration.
   Checking the nine recorded contradictions alone cannot exclude an
   omitted pattern.
4. Apply the projection and isolation lemmas to each locus and transfer
   finiteness through [orbit recovery](MaisO51/OrbitRecovery.lean).

## Replay

Run in the problem directory with a successful 9.12 build as `$base`.
The [driver](../experiments/run_m9_13_lean.py) verifies and copies the
prefix, then compiles both additions with warnings as errors and per-process
resource logs. The [checker](../experiments/check_m9_13_progress.py)
compares the [progress receipt](../certificates/milestone-9-13-progress-v1.json),
checks every axiom transcript against the standard three foundations
and tests corrupted forms, omitted patterns, proof shortcuts and incomplete
transcripts. It compares formulas with the stored input independently of
the unresolved enumeration proof.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$base = & $py -B -X utf8 experiments/run_m9_12_lean.py
if ($LASTEXITCODE) { throw "9.12 failed" }
$run = & $py -B -X utf8 experiments/run_m9_13_lean.py --base $base
if ($LASTEXITCODE) { throw "9.13 build failed" }
& $py -B -X utf8 experiments/check_m9_13_progress.py --base $base --run-dir $run
if ($LASTEXITCODE) { throw "Audit failed" }
```
