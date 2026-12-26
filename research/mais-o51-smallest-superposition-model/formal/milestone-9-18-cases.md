# Milestone 9.18 — Worked cases

**Status: partial.** The source is [8.9 §§2–4](../results/milestone-8-9-case-reconciliation.md)
and [the master theorem §7](../results/milestone-8-10-master-theorem.md).
The domain is 0 < S < 1, I > 0 and λ > 0. Winners minimize the original
joint integral plus penalty over all physical tuples. Sign reversal
keeps both biases fixed. Feature exchange is a separate operation.

<!-- case-progress-start -->
## Lean verification progress

**203 case modules and 1,477 theorems** passed individual builds and
the ordered source and axiom audit. The milestone remains open.
Each block counts one completed item within its row. Rows overlap
and have different costs, so they cannot be added into a percentage.

| Check | Passed | Left |
|---|---|---:|
| Fixed global winner counts | `█████` 5/5 | 0 |
| Strict restricted comparisons | `█████` 5/5 | 0 |
| Coexistence ray, side exclusions | `██████████` 10/10 | 0 |
| Coexistence ray, exterior coverage | `███████████` 11/11 | 0 |
| Coexistence ray, matrix tests | `███████████` 11/11 | 0 |
| Coexistence ray, uniqueness intervals | `███████████` 11/11 | 0 |
| Coexistence ray, all penalties and reciprocal | `█` 1/1 | 0 |
| Activation root, bounds and contraction theorem | `██` 2/2 | 0 |
| Activation root, coefficient test and equation identities | `██` 2/2 | 0 |
| Activation root, uniqueness in the original box | `█` 1/1 | 0 |
| Near-equal ray, global exchange and activation counts | `░░` 0/2 | 2 |
| Near-equal ray, cutoff and tail | `█` 1/1 | 0 |
| Near-equal ray, full seven-section count theorem | `░` 0/1 | 1 |
| Equal-importance regimes fully proved | `░░░░░░` 0/6 | 6 |
| Sparse ray, cutoff bounds and uniqueness | `░░` 0/2 | 2 |
| Singular example, isolation, nullity and global comparison | `░░░` 0/3 | 3 |
| Final milestone integration and verification | `░` 0/1 | 1 |

The coexistence ray is (3/5,9/10). All winner counts are proved.
The near-equal ray is (3/10,99999/100000). Its cutoff and tail counts
are proved. The axis-only ray and reciprocal transport are complete.
Open work includes the equal-importance diagram, near-equal exchange
and activation, sparse uniqueness, the singular example and final integration.
See the proofs and open comparisons below for the precise scope.
<!-- case-progress-end -->

## Verified components

* [HalfTrials](MaisO51/HalfTrials.lean) proves the physical perturbation
  identity at (1,−1/10,1/40,109/400). Loss minus the best axis value
  is −4741/30720000. At squared weight 1/2 and biases h/2 the loss
  identity holds on [0,1]. The exact trial h = 438/1000 improves on
  h = 7/16 and gives C > L(I) whenever L(I) > 0. The five restricted
  comparisons use the specified rational values or algebraic roots
  with the indicated side tests. They do not verify the restricted
  solver. At I = 1/2 the bound is negative.
* [HalfRoot](MaisO51/HalfRoot.lean) and
  [HalfRestricted](MaisO51/HalfRestricted.lean) prove the stated
  seventh-degree root is unique in (18/100,19/100). The derivative
  of V²/U has the sign of −P on [0,1]. Completing the square gives
  all equality conditions in this family at positive scale.
  [HalfReduction](MaisO51/HalfReduction.lean) proves the candidate
  value is below 91/1000 and rules out axes. The full winner formula
  is equivalent to excluding unequal magnitudes among representatives.
* [HalfGlobal](MaisO51/HalfGlobal.lean) closes that exclusion at
  (1/2,1,1/100). For the unique root h above the minimum is
  1/3 − halfScore(h)/2400. The two winners have squared weights
  halfScale(h), opposite signs and both biases h times that scale.
  In [HalfShape](MaisO51/HalfShape.lean) ordering and reversal cover
  both magnitude orders. With d the weaker to stronger magnitude
  ratio and T the inverse absolute product, the scaled excess over
  m is C T² − B T + A, C = 1/3 − m. At a winner the discriminant
  4 C A − B² vanishes. At C = 727/3000 it is strictly negative.
  [HalfSides](MaisO51/HalfSides.lean) excludes the affine chamber by
  completing a square and the mixed chamber by k = d + (1−d)u.
  [HalfOuter](MaisO51/HalfOuter.lean) uses k = du for d ≤ 9/10.
  For larger d only [3/4,7/8]² remains in the common chamber.
  [HalfLocal](MaisO51/HalfLocal.lean) compares with d = 1 and both
  coordinates equal to their mean. A positive sum of weighted squares
  for d < 1 at each endpoint extends by linearity to the full C interval.
  All box faces are included. The exclusion only divides by d or 1−d
  after proving the relevant strict inequality.
* [BoxBasis](MaisO51/BoxBasis.lean) and [BoxMatrix](MaisO51/BoxMatrix.lean)
  prove the positivity test for tensor polynomials of degree at most
  eight per variable. Integer coefficient tests use kernel reduction.
  [HalfBoxTrial](MaisO51/HalfBoxTrial.lean) rejects strict positivity
  of the first coordinate on the closed unit cube, where it vanishes
  on a face. Lean also checks subdivisions and identities relating
  coefficient lists to physical comparisons.
* [AxisExamples](MaisO51/AxisExamples.lean) gives the entire ray
  (3/5,1/50) by the participation floor. The cut is zero. For every
  positive penalty the minimum is 7/3750, the unique sign orbit is the
  first axis and none of the seven event kinds occurs. At (1/2,1)
  every penalty ≥ 5/48 has four axis winners.
* [ReciprocalCases](MaisO51/ReciprocalCases.lean) transports winners,
  values, counts and coexistence under exchange and penalty rescaling.
  For (3/5,9/10) the witness beats the axis by 372094489/252105000000
  at λ = 1/40. The limiting-axis estimate forces coexistence, also
  at the reciprocal cut.
* [ReciprocalEvents](MaisO51/ReciprocalEvents.lean) transports all
  seven event kinds in both directions. It exchanges output indices,
  preserves zero corners and distance, and uses min(ε,εI) in the
  one-sided limit test. Exact trials bound the first three fixed cases.
* [AsymmetricCases](MaisO51/AsymmetricCases.lean) excludes equal
  magnitudes at the first two fixed points. After reducing a symmetric
  representative to a common chamber, the scaled excess above the
  trial bound is a square plus a strictly positive polynomial. Lean
  checks the identities using squares and powers of x and 1−x on [0,1].
  The two orientations yield a positive multiple of four winners.
  Additional asymmetric pairs have yet to be excluded at 1/3.
* [FifthGlobal](MaisO51/FifthGlobal.lean) proves the exact count four
  at (1/5,1,1/200) and one representative with feature one stronger.
  [FifthShape](MaisO51/FifthShape.lean) uses the exact trial
  (r,T,h,k) = (489113,493748,62312,−129321)/100000 and the upper bound
  106592617/10⁹. [FifthBounds](MaisO51/FifthBounds.lean) excludes mixed
  and common weak rows. Completing the affine square gives a reduced
  polynomial in d = 1/r and h. Every ordered winner lies in
  [1/5,21/100] × [61/100,16/25] with minimum at least 106/1000.
  [FifthDeriv](MaisO51/FifthDeriv.lean) computes directional derivatives.
  [FifthConvex](MaisO51/FifthConvex.lean) proves strict convexity on
  every nonconstant segment in this rectangle for every allowed minimum.
  The missing converse for the reduced comparison is essential. At
  each point in the rectangle both squares can vanish simultaneously
  with T > 5/2 and k < 0, so the corresponding tuple is feasible.
  Nonnegativity on the rectangle and strict convexity give at most
  one zero. Equality recovers T and k uniquely. The earlier lower
  count gives existence, and the exchange count gives exactly four.
* [SymmetricTie](MaisO51/SymmetricTie.lean) uses x = 1−b/r at (3/5,1).
  The derivative numerator has a unique root in (79/100,4/5), giving
  a strict maximum of the symmetric tie penalty on [0,1]. Its scale
  yields loss equal to the axis and a lower bound on the global cut.
  At 0 < q ≤ 1/12, S = 1−q, I = q and λ = q²/10 the sparse trial
  has improvement q²(51/1280−1777q/4096). This covers the specified
  2⁻⁶⁰ point and its reciprocal. For 0 < I ≤ 1−S, every positive
  cut exhibits coexistence.
* [CaseIntegration](MaisO51/CaseIntegration.lean) imports the case
  proofs and algebraic engine jointly. It reduces the full 3/5 tie
  formula to excluding unequal magnitudes, verifies the equal-importance
  tail counts, and proves the 4/5 point has only unequal off-axis winners.

* [TieGlobal](MaisO51/TieGlobal.lean) proves the cutoff at (3/5,1)
  is exactly tieValue(a) for the isolated root a. The loss equals the
  axis value there. Both optimal axes and one symmetric off-axis orbit
  give six physical winners. [TieShape](MaisO51/TieShape.lean) uses
  the trial x = 792/1000 to bound the penalty strictly above
  33386/10⁶. At this lower rational penalty the scaled discriminant
  must be negative at the shape of any off-axis winner at the tie.
  [TieSides](MaisO51/TieSides.lean) and [TieOuter](MaisO51/TieOuter.lean)
  exclude all unequal shapes except d ≥ 19/20 with both coordinates
  in [77/100,41/50]. [TieLocal](MaisO51/TieLocal.lean) subtracts
  the equal shape at the mean coordinate. The penalty cancels and
  the difference is positive when d < 1. The diagonal comparison
  uses the exact penalty, including equality at the isolated root.
* [FourReverse](MaisO51/FourReverse.lean) excludes the reverse ordering
  at (4/5,5,1/100). Feature two has strictly larger magnitude.
  [FourForward](MaisO51/FourForward.lean) treats its reciprocal
  (4/5,1/5,1/500), so the common row is first. The second row must
  be mixed. [FourLocate](MaisO51/FourLocate.lean) confines d, h and
  the mixed coordinate k defined by d+(1−d)k to
  [13/20,37/50] × [49/50,1] × [13/20,81/100]. Its minimum lies in
  [103/10000,10364756/10⁹]. The exact trial uses
  (144368,139476,99259,91709)/100000 in the original scale chart.
  [FourPolynomial](MaisO51/FourPolynomial.lean) identifies the scaled
  discriminant and [FourDeriv](MaisO51/FourDeriv.lean) differentiates
  it along paths. [FourCurvature](MaisO51/FourCurvature.lean) checks
  both endpoints of the loss interval and bounds the three cross terms.
  [FourConvex](MaisO51/FourConvex.lean) gives strict convexity on
  nonconstant segments. [FourGlobal](MaisO51/FourGlobal.lean) proves
  the discriminant is nonnegative throughout this box by evaluating at
  the positive optimal scale. Thus there is at most one representative.
  Attainment, strict improvement and exchange give exactly two physical
  winners at the requested parameters.

* [ThirdBounds](MaisO51/ThirdBounds.lean) rules out affine and mixed
  weak rows for an ordered winner at (1/3,1,3987/10⁶).
  [ThirdLocate](MaisO51/ThirdLocate.lean) takes an explicit coverage
  hypothesis for the remaining common row. Under this hypothesis,
  d, h and the normalized weak coordinate lie in
  [458/1000,462/1000] × [659/1000,664/1000] × [41/1000,51/1000].
  [ThirdSample](MaisO51/ThirdSample.lean) checks one exterior box
  in isolation. It does not imply full coverage.
  [ThirdConvex](MaisO51/ThirdConvex.lean) uses a triangular change
  of directions to check strict convexity for every minimum in
  [10949/100000,10949195/10⁸]. [ThirdConditional](MaisO51/ThirdConditional.lean)
  proves feasibility throughout the box and derives the exact count
  four under the explicit covering hypothesis. The hypothesis says
  that every point in the unit cube either has positive thirdCommon
  or belongs to thirdBox. [ThirdCover](MaisO51/ThirdCover.lean) proves
  it using 23 sections, 269 strict positivity tests and eight leaves
  inside thirdBox. [NaturalBoxes](MaisO51/NaturalBoxes.lean) justifies
  natural-number computation of the signed tests and checks a failing
  boundary example. [ThirdGlobal](MaisO51/ThirdGlobal.lean) discharges
  the hypothesis and proves four physical winners, with one representative
  having strictly larger first magnitude. All five fixed counts in §2
  now have unconditional proofs.

* [CoexistBounds](MaisO51/CoexistBounds.lean) proves the strict lower
  endpoint of the narrow enclosure by a rational trial at coLo.
  [CoUpper](MaisO51/CoUpper.lean) proves the strict upper endpoint.
  The open interval has width 10⁻²⁴ and the reciprocal interval is
  scaled by 10/9. At coHi, [CoExclude](MaisO51/CoExclude.lean)
  reduces the two orderings, including equal magnitudes, to positivity
  on the forward common cube. [CoCover](MaisO51/CoCover.lean)
  isolates [0.770,0.790] × [0.850,0.870] × [0.955,0.980].
  [CoQuad](MaisO51/CoQuad.lean) bounds the Hessian from below by
  1/1000 times the identity there. [CoLocal](MaisO51/CoLocal.lean)
  proves strict positivity using the gradient at a rational center
  and a second-order bound along each segment. At coHi all winners
  are axes. Coexistence at the actual cut makes the comparison strict.
* [PackedBoxes](MaisO51/PackedBoxes.lean) checks batches of integer
  coefficients as digits of natural numbers. Componentwise upper
  bounds prevent carries. The soundness theorem implies the earlier
  boxCheck predicate. Explicit kernel tests reject positivity on a
  vanishing face and accept a positive third-case box.
  [GridCheck](MaisO51/GridCheck.lean) proves exhaustive coverage by
  bisection with shared closed faces. [LoGrid](MaisO51/LoGrid.lean)
  uses this at coLo for both orders and all three weak chambers.
  [CoLocate](MaisO51/CoLocate.lean) transports the exclusions to the
  cut by penalty monotonicity. [CoMidpoint](MaisO51/CoMidpoint.lean)
  and [CoFeasible](MaisO51/CoFeasible.lean) check the midpoint
  comparison at the exact cut, including positivity of the scale.
  [CoCount](MaisO51/CoCount.lean) proves that at the cut there is
  exactly one off-axis sign orbit. Together with the optimal axis
  this gives four physical winners in either orientation. Above
  the cut CoexistBounds gives exactly two in either orientation.
* [SymmetricOrbit](MaisO51/SymmetricOrbit.lean) proves there is at
  most one symmetric winning orbit for all 0 < S < 1, I = 1 and λ > 0.
  Two distinct zeros of the nonnegative symmetric excess would
  give three stationary points by Rolle's theorem and hence two zeros
  of the slope numerator. [SymmetricTurn](MaisO51/SymmetricTurn.lean)
  and [SymmetricSlope](MaisO51/SymmetricSlope.lean) exclude this.
  [EqualBoundary](MaisO51/EqualBoundary.lean) identifies the unique
  root S₀ of the stated sextic in (0,1), strictly between 0.13355
  and 0.13356. It expresses the physical count as two for a present
  symmetric orbit, four per stronger-first asymmetric representative
  and four for the axes exactly when λ ≥ C.

* [RayBounds](MaisO51/RayBounds.lean) through [RayRange](MaisO51/RayRange.lean)
  bound the minimum m for every positive penalty at (3/5,9/10).
  The parameter x = 19/75 − m lies in [127/750,411/2000).
  The trial uses d = 78/100, h = 86/100, k = 967/1000 and T = 137/100.
  The affine discriminant is positive in both orders.
  [RayTrial](MaisO51/RayTrial.lean) subtracts the discriminant of a
  feasible trial after dividing by d². The penalty term cancels.
  Linear interpolation in x checks each closed interval from both ends.
  [RayLocate](MaisO51/RayLocate.lean) reduces the off-axis comparison
  to the forward common chamber under the side exclusions.
  [RayWindow](MaisO51/RayWindow.lean) proves uniqueness conditional on
  those exclusions, localization and a strict midpoint inequality.
  The ten side intervals and eleven common-chamber intervals are
  independent subdivisions of x. The full subthreshold count is open.
* [MatrixPacking](MaisO51/MatrixPacking.lean) and
  [MatrixBox](MaisO51/MatrixBox.lean) certify positive definite
  symmetric matrices of tensor polynomials. Two completed squares
  and a positive remainder give strict positivity on nonzero vectors.
  The test rejects the zero matrix. [RayGradient](MaisO51/RayGradient.lean)
  verifies both derivatives along segments for d > 0.
  [RayConvex](MaisO51/RayConvex.lean) uses d⁴ times the Hessian, so
  its entries are polynomials. Endpoint positivity gives strict
  convexity on every nonconstant segment inside a verified box.
* At (3/10,99999/100000), [LowRoot](MaisO51/LowRoot.lean) uses the
  two equations in the [threshold certificate](../certificates/unequal-activation-ray-threshold-v1.json).
  The first has a unique root f in [0,1], between 0.21313319 and
  0.21313320. Solving the second for λ gives lowPenalty f, strictly
  between 63/5000 and 3989867/240000000. [LowLower](MaisO51/LowLower.lean)
  constructs a strict improvement for every smaller positive λ by
  continuity at d = 0 followed by a feasible choice with 0 < d < 1/10.
  [LowExclude](MaisO51/LowExclude.lean) proves every winner at the
  proposed cutoff lies on an axis. The only delicate branch is affine
  in forward order. [LowAffine](MaisO51/LowAffine.lean) splits at h = 3/4
  and proves strict positivity for d > 0 even when the limiting
  discriminant vanishes. [LowEnd](MaisO51/LowEnd.lean) proves the Cut
  equivalence and the exact axis family with two configurations at and
  above the cutoff. The dual scales the penalty by 100000/99999 and
  exchanges features. This proves the threshold directly without
  relying on the earlier numerical root contraction.

- [RayAllSides](MaisO51/RayAllSides.lean) covers ten closed ranges of
  19/75 minus the minimum, including their shared endpoints. Its comparisons
  exclude mixed charts and the reversed common chart. The eleven exterior
  checks place remaining candidates in the boxes for [RayWindow](MaisO51/RayWindow.lean).
  All eleven strict midpoint comparisons passed. The proof uses two
  endpoint matrices on each interval. Positive definiteness extends
  between endpoints by affinity in the minimum parameter. The common
  positive factor d⁴ preserves the sign on d > 0. [RayGlobal](MaisO51/RayGlobal.lean)
  combines the intervals for every positive penalty. Below the cutoff
  existence and uniqueness give one off-axis orbit. At the cutoff the
  axis pair joins it. Above the cutoff only the axis pair remains.
  Thus the counts are 2, 4, 2. Feature exchange sends importance 9/10
  to 10/9 and the cutoff c to 10c/9, preserving these counts.
- [CubeBounds](MaisO51/CubeBounds.lean) bounds each polynomial and its
  Lipschitz constant on the closed unit cube by the sum of absolute
  coefficients weighted by one plus total monomial degree. [CubeFixed](MaisO51/CubeFixed.lean)
  checks twice this cost against each positive denominator. This gives a
  self-map contracting by at most 1/2. The identity map fails the test.
  [ActData](MaisO51/ActData.lean) checks the integer coefficients for the
  [activation input](../certificates/unequal-activation-transition-v2.json).
  The three coordinates are d, 1 − f and λ with g fixed at 1. Reflecting
  f preserves the common radius of 10⁻⁴⁰. [ActIdentity](MaisO51/ActIdentity.lean)
  verifies each row after substitution and proves that a fixed point
  is equivalent to zero residual. [ActBox](MaisO51/ActBox.lean) proves
  existence and uniqueness in the unscaled box and bounds λ between
  0.0020732498 and 0.0020732500. A local root alone cannot
  establish global optimality or a change of activation.

## Open comparisons

The [equal-importance table](../results/milestone-4-complete.md)
requires all six intervals, the boundary order, switches and ties.
The near-equal
ray requires the exchange and activation sections and whole-ray exclusions.
The sparse region needs the cutoff bounds and uniqueness proof.
The [singular example](../results/singular-interface-winner.md)
needs isolation, Hessian rank and global exclusion. Earlier external
replays are separate evidence.

## Reproduction

Three 9.17 declarations conflicted with names in earlier proofs. Their
new names are sign_match_scale, SignCovered and chart_boolean_formula.
The [v2 receipt](../certificates/milestone-9-17-engine-v2.json) supersedes
v1 for these sources. The rebuild and 50 negative controls passed.
The progress table records individual builds and an ordered source
and axiom audit. Joint import of all 203 modules through RayGlobal passed.
Both ray_count_dual and act_physical_root use only propext, Classical.choice
and Quot.sound. Classical choice
allows case splits and selection from existence statements. No executable
selection claim follows from these results.

Continue the [9.17 replay](milestone-9-17-engine.md) in the problem
directory in the same PowerShell session.

```powershell
$stages += @('--engine',$engineRun)
& $py -B -X utf8 experiments/run_m9_18_lean.py @stages
if ($LASTEXITCODE) { throw "Case build failed" }
```
