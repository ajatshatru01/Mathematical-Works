# Milestone 9.15 — Disappearance and participation

**Verified** by `MaisO51.disappearance_target : DisappearanceTarget` in
[Disappearance](MaisO51/Disappearance.lean). This is conclusion III as
defined in [Targets](MaisO51/Targets.lean), with no additional hypotheses.
The source argument is [8.6 §§1–3](../results/milestone-8-6-disappearance-audit.md).
The physical model, loss, axes and cut use [Model](MaisO51/Model.lean).
No claim about the remaining conclusions of the master statement is made here.

## Statement and assumption audit

| Source clause | Lean implementation and boundary check |
|---|---|
| Domain | `RayDomain S I` means 0 < S < 1 and I > 0. All parameters are real. Positive penalties are quantified separately. Loss at zero is evaluated directly, with no winner or admissibility assumption there. |
| Improvement | `Improves` quantifies over every physical configuration. Axis lower bounds exclude axes from strict improvements. The gain denominator is positive precisely off axis. `improves_gain` proves both directions. |
| Existence and uniqueness | `cut_sup` uses the nonempty, bounded set of unrestricted off-axis quotients. Taking the maximum with zero handles an empty positive improvement interval. `cut_eq_of_spec` uses the midpoint argument of `MaisO51.cut_unique` in [Checks](MaisO51/Checks.lean) using only the two cut relations. Uniqueness precedes the proof of extra properties. |
| Scaling | `axis_swap`, `improve_swap`, `cut_swap` use feature exchange and the positive I to scale both loss and penalty. The conclusion is exactly `Cut S (1/I) (c/I)`. |
| Strict upper bound | `strict_axis_normal` truncates each squared weight at one and uses the strict scalar floor for a nonzero cross term. The nonnegative residual is v times the sum of (1−a−Ib)² and I(1−I)b². `gain_bound` excludes an attained quotient at the axis value. `strict_cut_normal` treats zero, a tie, and a nonattained positive cut separately. `strict_cut` returns to the original order. |
| Positive penalty classification | `cut_super` gives superposition exactly below the cut. `cut_minimum` gives the axis value at and above the cut. `cut_above` uses the midpoint to rule out an off-axis tie strictly above the cut, and the exact axis family in both directions. |
| At a positive cut | `cut_tie` gives the off-axis winner equivalence. `cross_mono` adds the two global comparisons, then uses c−l > 0 and compares absolute values. It applies to every pair of winners without assuming uniqueness. |
| Without coexistence | `cut_distance` proves the ε–δ statement for every winner from below. `limiting_axis` assumes I ≤ 1 only for the numerical inequality. Both axes are allowed at I = 1. |
| Participation | `participation_target` proves nonemptiness, boundedness below, both strict endpoint inequalities, the explicit lower bound, the strict comparison with min(I,1/I), and the equal-importance trial inequality. The infimum ranges over the original joint integral errors with second error strictly below v. No minimizer of the ratio is assumed. |

[CutBase](MaisO51/CutBase.lean) proves the cutoff and boundary comparison
lemmas. The [final assembly](MaisO51/Disappearance.lean) also exposes
`cut_zero_iff`, including equality at the participation threshold,
`cut_coexistence`, the equivalence with quotient attainment at a positive
cut, and `forced_coexistence`, the contrapositive of the limiting estimate.

## Analytic steps

[Slices](MaisO51/Slices.lean) conditions on the target coordinate, bounds
the uniform part on a subinterval and retains the full interference law.
For participation, pair y and y+2/3 on [0,1/3]. A zero prediction contributes
x². Otherwise the squared errors sum to at least 2r²/9 for signed cross
term r. With h = min(1,4r²), this gives h min(x²,1/18). The split point
√2/6 gives integral (1−√2/9)/18. Both uniform factors and interval length
1/3 give the coefficient q²(1−√2/9)/54.

[Participation](MaisO51/Participation.lean) bounds each eligible ratio
directly. If the first squared weight is at most 1/2, the scalar floor
gives first error at least v/4. Otherwise the saving in the second
coordinate is at most vh. The division uses a strictly positive saving.
For equal importance, `scalePoint 1 S S 2` has squared weights 1/2,
cross term −1/2 and biases q/2. The common chamber formulas show strict
improvement for every positive penalty below q S⁴(1/3+q/4).
This supplies both an eligible ratio below one and a cut lower bound.
Reciprocal scaling covers I > 1.

[CutNear](MaisO51/CutNear.lean) uses the compact axis sublevel at c/2.
A sequence violating a neighborhood condition from below has a
subsequence converging to a tuple with loss at most the axis value at c,
by joint continuity from the affine penalty formula. The axis value is
minimal there. Without coexistence that tuple belongs to the axis family.
The argument works for every open condition about the penalty and tuple.
In particular it gives distance to the set even when limiting signs vary.

[AxisLimit](MaisO51/AxisLimit.lean) uses that neighborhood result to
prove c ≤ (I−q)v/2. If it failed, choose a fixed small d > 0 so that
2Iv < 2c+(I+q(1−d))v. Near the first axis the weak output is fully active
and the strong output active for x ≥ d. The weak optimum has error
((1−w₂²)²+r²)v by affine balance. The conditional variance on the strong
slice gives at least q(1−d)r²v. At a winning off-axis tuple these bounds
contradict 2Iv < (2l+(I+q(1−d))v)w₁² after multiplication by w₂² > 0.
For the other possible axis at I = 1 the same argument applies after
feature exchange. This proof uses a fixed neighborhood and requires no
rate of convergence.

## Reproduction and trust

Run the [9.14 sequence](milestone-9-14-count.md) in the problem directory,
then continue in that PowerShell session.

```powershell
$stages += @('--count',$countRun)
$disappearanceRun = Invoke-IsolationStage run_m9_15_lean $stages
& $py -B -X utf8 experiments/check_m9_15_disappearance.py @stages --run-dir $disappearanceRun
if ($LASTEXITCODE) { throw "Disappearance audit failed" }
```

The [driver](../experiments/run_m9_15_lean.py) checks the previous receipt
and runs the pinned Lean compiler with warnings as errors. The
[checker](../experiments/check_m9_15_disappearance.py) verifies the six
module records, imports, hashes and axiom reports. Its 38 negative
controls cover 26 clause deletions, four altered conclusions, forbidden
proof and axiom samples, and one incomplete report per module.
The [receipt](../certificates/milestone-9-15-disappearance-v1.json)
records 46 theorems among 51 declarations. The permitted foundations
are propositional extensionality, quotient soundness and classical choice.
The proof uses classical real analysis, including choice of sequences,
suprema and infima. It makes no claim of an executable selection algorithm.
There are no numerical tolerances or random inputs.
