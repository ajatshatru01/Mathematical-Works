# Singular-winner investigation: reduced affine equations

**2026-12-23 update.** The [strict interior theorem](intermediate-singularity-bands.md)
supersedes the partial bounds and open occurrence entries below.
The final coverage report is [hybrid-join-complete.json](../certificates/hybrid-join-complete.json).
The isolated singular winner at the activation seam remains valid.

**2026-12-22 sparse endpoint update.** See sparse-singular-limit.md and
sparse-singular-cutoff.md. The new analytic exclusion applies to both
strict chambers for 0 < 1-S ≤ 2^(-52345220860160521584590750482433)
uniformly in the positive importances and penalty. The proof uses
compact-ratio derivatives, a separate mixed near-axis expansion and
both correction terms in the common near-axis cubic. The intermediate
strips between the earlier bounds and this endpoint are unresolved.
All new checks exited. The first corner calculation failed and its
corrected formula is included in the successful replay.

**2026-12-22 update, superseding the c910 restart below.** The 154
original cells and all remaining restart paths have been resolved.
The new audited bounds are 0 < S ≤ 5/16 in strict common/common and
0 < S ≤ 13/16 in strict mixed-weak for unequal nonzero magnitudes,
positive importances and positive penalty. See paired-cubic-exclusion.md
and ordinary-band-joins-v3.json. All new runs exited successfully.
The complementary higher bands remain open outside known exclusions.

Status: **verified parameter elimination; global occurrence/absence unresolved**.

The numerical discovery attempts comprise 12 initial common-chart starts,
60 three-chart starts (seed 7107), and 45 mixed-cusp continuation points.
The three-chart run found two low-residual proposals on one mixed cusp branch;
17 continuation points had residual below 1e-5. All these well-resolved
proposals lie above the axis optimum. These are numerical observations, not
certificates of stationary roots, global exclusion, or universal absence.
Outputs and instrumented logs remain under experiments/output.

The direct rational-Hessian construction was stopped for memory safety after
about 6.7 hours. Its observed worker used roughly 6.2 GiB RSS, with peak RSS
roughly 6.8 GiB; available physical memory fell below 0.5 GiB (97.5% used).
The command was verified before termination outside the restricted process
view. The completion record reports failure, not an exclusion result.
After stopping it, available physical memory recovered to about 5.1 GiB.

The replacement polynomial-Jacobian formulation completed but both 30-second
exact feasibility calls returned UNKNOWN. A second formulation using the
existing affine continuation equations built in roughly six seconds; its
interior and activation-seam calls also returned UNKNOWN. None of these
results certifies emptiness. No solver timeout was interpreted as a proof.

## Verified elimination

Use the exact affine-weak A,B,N,D and positive rational factor k from
check_dense_stationary_shape.py, extended to arbitrary strong/weak importance
w>0 as in check_unequal_affine_continuation.py. Set

    U = B D - N A,
    E = [d(N A_d - 2D B_d) + 2U]/[d(1-S)k].

The equation E=0 is affine in w. Writing E=E0+w*Ec, the exact identity is

    Ec = -6d(3S+1)(D-d^2 N).

At any affine-weak global non-axis winner rho=N/D>0 and the weak squared
weight is c=rho*d^2. Its bias-minimized scalar loss is
v*((1-c)^2+t^2), whose signal derivative is 2v(c-1).
The established strictly negative signal-derivative theorem therefore gives
c<1. Thus D-d^2 N>0, and the coefficient Ec cannot vanish at a global winner.
Consequently the exact importance is

    w = E0/[6d(3S+1)(D-d^2 N)].

This eliminates w without losing any global affine-weak winner. It also
explicitly excludes the otherwise exceptional zero-coefficient case by the
global signal theorem, not by genericity. The strict affine chamber and its
activation boundary retain the same signal derivative by C2 matching.
The existing scale/penalty identities then eliminate rho and lambda.

`check_affine_importance_elimination.py` checks the coefficient identity,
substitution into E, the centered affine scalar loss and derivative, and a
false denominator identity. Evidence is
`certificates/affine-importance-elimination-v1.json`.

For the four-variable probe, V=(U-(1-S)dE/72)/d^2 gives lambda=V/(2N)
on E=0. With X=E_f partial_d-E_d partial_f, a regular stationary branch
has fold numerator F=N X(V)-V X(N). A singular minimum must satisfy F=0;
at an interior regular point its cubic necessary condition implies
X(F)=0 or X(t)=0. If grad E=0 the tangent is zero and these necessary
conditions are automatically retained. The activation seam is tested
separately without imposing the interior cubic equality. These are necessary
conditions, not global selection criteria; SAT alone would still require
full global certification. The importance-eliminated cover computations below
supersede the earlier not-yet-executed status; they have not proved emptiness.

## Reduced affine exclusion chain (2026-12-08)

The precise predicates and denominator audit are in
`affine-singularity-reduced-proof.md`. These cover both feature orientations
through arbitrary positive strong/weak importance, retain the activation
seam separately, and retain zero tangent and zero interference-derivative
cases. The fold polynomial has degree 41. An unresolved box is not a
singular winner or a positive-dimensional minimizing family.

| Computation | Excluded boxes | Unresolved boxes | Verification scope |
| --- | ---: | ---: | --- |
| Initial coarse cover | 266 | 220 | Independently replayed, including false-claim controls |
| Exact open-cube cover, depth at most 24 | 17,512 | 5,273 | Independent replay passed, including full accounting and false region/interface exclusions |
| Integer multiplier pass on those 5,273 leaves | 4,206 | 1,067 | No-optimizer replay passed; missing-region and zero-multiplier controls rejected |
| Fresh normalization and open-face multiplier pass | 0 additional | 1,067 | Completed; no additional exclusion |
| Two feasible symmetric trial competitors | 641 additional | 426 | Independent unbounded-integer witness replay passed, including false-claim controls |

The last pass uses actual feasible competitors with normalized biases q/4
and q/2 and exact optimal scales along those trial shapes. Its comparison
identities passed an independent original-objective check and false-sign
and false-value controls in `certificates/affine-trial-cut-check-v1.json`.
This is a stronger necessary global condition than axis/swap comparisons
alone. The trial witness replay uses unbounded integers and calls no LP.

These completed computations have stage/counter events, CPU and memory samples,
separate error logs and completion records under `experiments/output`:
`affine-singular-trial-multiplier-v1/`, `affine-multiplier-replay-v1/`,
and `affine-exact-cover-replay-v1/`. Their counters are counts of boxes,
not estimates of the fraction of the mathematical theorem proved.

The trial-witness replay also completed successfully in 1,179.8 seconds.
All 641 new exclusions passed; missing-region, zero-multiplier and false
internal-face controls were rejected. The retained union consists of 425
boxes with d<=3/256 and one box with 255/256<=q,d<=1 and 0<=h<=1/256.
The assembled partial-chain audit is
`certificates/affine-exclusion-audit-summary-v1.json`.

The axis-limit quadratic and its simple-root property were checked in
`certificates/affine-axis-limit-v1.json`. A subsequent exact tangent
construction isolates one interior resultant root as a candidate boundary
degeneracy. Physical-root filtering and independent Taylor verification
remain pending; it is not a certified singular global winner.

The remaining universal claim is **unverified**. Completing an affine cover
would still leave common/common and mixed-weak charts and their interfaces.
Finite winner counts on previously completed rays do not establish global
Hessian nonsingularity elsewhere.

### New limiting exclusion

`affine-singularity-boundary-scaling.md` proves that no sequence of affine
singular global winners can have q->0, d/q->y0>0 and (1-h)/q^2 tending to
a finite limit. The double-scaled fold and axis comparison contradict the
identity (3-4x)P-(x-1)T=-2x^2. Exact coefficients and a false-sign control
are recorded in `certificates/affine-double-boundary-v1.json`. The further
corner d/q->0, unbounded scaled coordinates, and uniform numerical bounds
in q remain open. No finite unresolved boxes were removed using this limit
argument alone.

The remaining task is to use the three-variable rational relation to prove
the required global exclusion, or find and certify a genuine singular global
winner. Common/common and mixed-weak chambers and all relevant interfaces
remain part of the universal obligation. No model-wide completion is claimed.

## Completed near-axis target (2026-12-08)

The 425 near-axis boxes from the earlier 426-box remainder are now fully
excluded for positive-penalty singular affine-weak global winners:

| Stage | Exclusions | Remaining target boxes |
| --- | ---: | ---: |
| Saturated cusp equations | 414 | 11 |
| Sign-audited saturated axis comparisons | 2 | 9 |
| Proved bounded sparse chart | 9 | 0 |

Every stage passed independent replay. The first two stages retain exact
integer multiplier witnesses. For the last nine, exact bounds d<q and
1-h<q^2 justify a bounded coordinate transformation. All three singularity
cases are then excluded with 41 Bernstein leaves (10 cusp, 1 zero
interference derivative, 30 activation seam). Independent Horner substitution,
closed-upper-face bounds, full coverage, and false-claim controls passed.

The candidate limiting degeneracy is covered by this completed partition;
the corrected v2 axis-comparison certificate also excludes a rational
neighborhood. A sign-handling bug in the original v1 comparison was caught
by independent replay. That certificate is explicitly invalidated and kept
for provenance; only corrected, replayed comparisons enter the final proof.

The assembled completion audit verifies 425=414+2+9, checks every input
hash and retained box, and rejects an omitted remainder or out-of-chart box.
See `near-axis-singularity-exclusion.md` and
`certificates/affine-near-axis-completion-v1.json`.

Only one affine box remains from the original complete-cube audit:
255/256<=q,d<1 and 0<h<=1/256. Common/common and mixed-weak chambers remain
separate obligations. Thus this requested near-axis target is complete;
the model-wide singularity and continuous-family audit is not.

## Affine completion and equal-magnitude exclusion (2026-12-08)

The final affine box is now excluded. Three exact endpoint-cone
Bernstein certificates and independent replay complete the whole
affine-weak chamber, including its activation seam and both feature
orientations. See `affine-singularity-exclusion-complete.md` and
`certificates/affine-singularity-exclusion-complete-v1.json`.

The equal-magnitude common/common boundary is also complete. An independent
fourth-order Taylor audit and exact coverage replay exclude every
competitive singular symmetric candidate. The coverage comprises 2,789
initial exclusions, 335 boxes transferred to two endpoint cones, 47 cone
exclusions and two final boxes resolved by exact saturation identities.
See `symmetric-singularity-exclusion.md` and
`certificates/symmetric-singularity-exclusion-v1.json`.

Strict bias curvature is proved throughout the remaining chambers and
their positive-bias interfaces. It gives a regular implicit bias equation
and reduces physical singularity to the weight Schur complement.

**Still unverified:** exclusion or occurrence of singular global winners
at unequal magnitudes in common/common, mixed-weak, and their shared
activation interface. No model-wide absence of continuous minimizing
families is claimed. Compact stationary fold inputs are a reduction,
not an executed global exclusion. A slower direct quartic calculation is
redundant evidence; the successful independently audited homogeneous
derivation is the proof dependency.

## Singular global winner established (2026-12-21)

The universal exclusion is disproved. At S=4/5 the mixed/common
interface contains an isolated singular global winner with one sign
orbit and two configurations. The exact root, positive one-sided cubic
bounds and all 2829 leaves in six charts passed independent replay.
See `singular-interface-winner.md` and
`certificates/singular-interface-winner-v1.json`.

Both strict interiors have certified local exclusions near this example,
including variation in S, I and lambda. See
`certificates/singular-interior-guard-v2.json`. The possible exceptional
parameter set for strict-interior singular winners has dimension at most
one for each fixed S. The global strict-interior occurrence questions
and model-wide continuum question remain open. The interface witness
itself has a finite fiber.

## Universal finiteness and strict interior tests (2026-12-21)

The continuous-family question is closed. The complex projection argument
in `finite-minimizing-fibers.md` proves finite global fibers at every
admissible triple and yields a coarse upper bound of 9184 configurations.
The algebra and physical equations passed separate exact checks.

The strict interior tests certified three positive-penalty singular
common/common local minima that lose to both axes. A mixed-weak example
has negative reduced quartic and loses to an axis. The examples do not
exhaust either strict interior. See `strict-interior-singularity-tests.md`.

## Paused at user request — 2026-12-21

See `interior-transverse-regularity.md` for the proof, corrected replay
inputs, logs and resume point. All exceptional kernel directions have
been excluded at strict interior global winners. Mixed-weak winners are
excluded below S=7/16. Ordinary ratio-changing singularity remains open
in both strict interiors. The next comparison has not been started.

## Resumed 2026-12-22

See ordinary-interior-comparison.md and its two independent replays.
Mixed singular winners are excluded through S=13/25. Both charts have
strict ratio lower bounds and a common/common tube around three losing
examples is excluded. The universal interior comparison remains open.

## Joint bias and fourth-order comparison, 2026-12-22

See common-low-fourth-order.md for the independently replayed exclusion
of singular global common/common winners for 0<S<=1/32. The proof uses
the whole 76-root low-S frontier from the earlier transverse certificate.
See stationary-branch-mergers.md for local stationary triple and double
roots in both charts and the precise limit of those occurrence claims.

The exploratory ordinary_implicit_chart.py 30000 full1 run took 108.5 s.
The first-order rational enclosure retains the shared bias equation,
contracts k by a half when justified, and bounds the Schur determinant
and its kernel derivative. It uses the 1/32 grid after the earlier
determinant/cubic screening. In mixed 49 cells strictly below the new
cut were skipped. Of 7,040 tested, 2,227 were screened out and 4,813
were inconclusive. In common 9,069 of 15,348 were screened out, leaving
6,279 inconclusive. These counts predate the independent common low
certificate. They are neither a certified partition nor root counts.
Both wide and retain must travel forward. See the implicit-frontier-1
logs and implicit-{mixed,common}-full1.json. No global theorem depends
on the preliminary floating-point grids or these screening counts.

Next investigate a uniform fourth-variation or cubic test away from
the small common corner, especially where the signal normalizers tend
to zero. Keep S>1/32 in common and S>13/25 in mixed outside the other
proved exclusions. The unrestricted ray comparison remains a separate
engineering audit.

## Eight additional audited bands, 2026-12-22

See strict-interior-band-audit.md for the current theorem and commands.
The strict mixed exclusion now reaches S=3/4 and the strict common
exclusion reaches S=9/32. The eight new proof inputs contain 15,076
mixed and 13,893 common leaves. ordinary-band-joins-v2.json checks
hashes and joins and rejects a missing band, a gap and an overstated
endpoint. The v1 summary predates the m22 proof.

**Unverified search.** At 9/32 ≤ S ≤ 5/16 the c910 run reached its
12,500-node budget. It traversed 250 of 628 parents, leaving 154 cells
at depth 36, seven queued paths in the current parent and 377 untouched
parents. No part of this run is used in the theorem. The attempted
optimized parabolic path enclosed zero on all 154 cells. Its formula
has not been independently audited. The next useful test is to bound
the derivative of the cubic after eliminating the common bias equality
near d=1, where the symmetric cubic vanishes automatically. Do not
use the old resume option alone, which expects no depth-cutoff cells.

The full set of 538 restart paths is in
experiments/output/ordinary-restart-c910-v1.json. Combine these with the
recorded rows of experiments/output/cross-c910.json. The accounting
check freeze_singular_frontier.py verifies the complete prefix covering
and rejects a deleted path. Its report includes the sampled CPU and
peak memory of the actual interpreters. Logs are under experiments/output
in cross-common-910, optimal-common-2, freeze-bands-1 and the folders
named in the band proof. All runs have exited. Mixed S>3/4 and common
S>9/32 outside the existing shape exclusions remain open.
