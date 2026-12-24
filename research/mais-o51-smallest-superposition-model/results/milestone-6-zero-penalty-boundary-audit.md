# Zero-penalty boundary audit in the low-sparsity interval

## Statement and scope

**Verified analytic extension of the existing exact exclusions, subject to final
independent audit.** At I=1, lambda=0, in a neighborhood of S1 and S2,
the full set of global minimizers is exhausted by the symmetric and the
single competitive asymmetric families of `milestone-4-low-ray-exchange.md`.
At S1 only the asymmetric orbit wins (four configurations including
feature exchange and weight reversal). At S2 the asymmetric and symmetric
orbits coexist (six configurations). There are no extra zero-penalty
minimizers outside these families, including continuous families.

This strengthens the earlier statement about limits of positive-penalty
winners. The proof below checks the zero-penalty hypotheses directly;
being such a limit is not an assumption. It does not classify the full
unequal-importance domain.

## Strict sub-axis value and compactness

For every 0<S<1 the feasible equal-magnitude trial described in
`milestone-4-symmetric-family.md` has reconstruction strictly below v at
zero penalty. Therefore the global value is strictly below v. Every global
winner is non-axis and both scalar losses are strictly below v<q/3.
In the present sparsity intervals the scalar lower bound bounds each
squared signal by 25: for a>=25 its loss is at least
(q/3)(24/26)^2>v. A bias minimizing its scalar loss is live; an upper
bias bound follows from the positive double-atom mass and the loss bound.
The strict gap from the axis value excludes limits on either weight axis.
These give compactness of the competitive set locally uniformly in S.
The same strict trial gap and scalar bounds persist for nearby I and
nonnegative lambda, supplying the compactness needed for local continuation.

## Sign and bias conditions at zero

The sign-exclusion proof in `milestone-4-sign-exclusion.md` uses positive
regularization to infer scalar competitiveness and to exclude identical
positive-sign predictions with value at least v. The strict sub-axis
reconstruction gap supplies both facts at zero. On S<=4/5 all its residual
chamber exclusions use only scalar competitiveness, and changing the sign
leaves the zero penalty unchanged. Hence every zero-penalty winner here
has opposite signs.

Both biases are positive as well. In the logarithmic weight derivative
used in `opposite-global-bias-positivity.md`, the other coordinate's noise
derivative is strictly positive by T2 of `scalar-reduction-theorems.md`.
Thus even when the penalty derivative is zero, stationarity still forces
2a F_a+t F_t<0. The same exact positive factorizations for a nonpositive
stationary bias contradict this. No strict positive-penalty term is needed.

## Closed zero-penalty face of the chamber exclusions

Order the weights, with r the larger squared signal and 0<d<=1 the ratio.
The opposite-sign optimal bias is unique. A fully active strong output
forces a fully active weak output at its centered optimum; together their
loss is at least v. The positive strong bias therefore lies in (++-+),
and the weak chamber is (++--), (++-+) or (++++), including interfaces.
At d=1 bias uniqueness gives the symmetric family, already classified at
zero in `milestone-4-symmetric-family.md`. Consider d<1 from now on.

For finite-bias stationarity use r=N/D, with N,D>0. The scale equation
at zero is U=BD-NA=0. The existing exact exclusions apply on this face:

* `check_central_rays.checks` uses -U as a strict exclusion predicate;
  at U=0 it is zero and excludes nothing. Its other predicates are bias
  and ratio stationarity, axis/trial comparisons, and scalar bounds.
  The central interference test is removed by the `[1:]` slices used
  in the low-sparsity checks. No central interference bound is imported.
* `probe_dense_finite_bias.proof('++--', ...)` excludes the remaining
  weak (++--) chamber on [1/4,.5017]. Its trial comparison contains U
  polynomially, not in a denominator, so includes U=0. The weak-bias
  feasibility bound is a scalar stationarity condition independent of
  regularization.
* `check_intermediate_exchange.low_separation` excludes asymmetric
  common-chamber points with t>=1/2, and localizes the others to
  9/25<d<2/3. The directional curvature exclusion is necessary also
  for a minimum at zero; its penalty term simply vanishes there.
  `affine_family` supplies the affine ratio bound and monotone penalty
  curve, again with -U rather than division by U.
* `probe_low_chambers.clean` cancels only d,1-d,S,1-S. These are
  strictly positive in the asymmetric case at issue. It does not cancel
  U or lambda. The separate symmetric case accounts for d=1.

These are the previously certified closed polynomial covers used by the
low-ray theorem, now with their hypotheses checked at U=0. Thus the
remaining asymmetric candidates belong to its single joined affine/common
stationary curve. Its uniqueness proof and fold orientation use the
fixed-penalty derivative 4tt'(lambda-L). At lambda=0 an increasing L
root is not a local minimum; at a minimum fold the derivative has the
same sign on both sides, also excluding a minimum. Consequently at most
one asymmetric orbit can be a zero-penalty winner. Chamber interfaces
remain included by the matching second derivatives.

Near S1 the unique decreasing zero lies at the activation interface when
S=S1. The strict asymmetric-versus-symmetric comparison in
`check_low_zero_exchange.lower` excludes the symmetric orbit throughout
that neighborhood. Near S2 the decreasing common-chamber zero lies in
.56<d<.57 and is analytic. The existing strict value-derivative comparison
and endpoint signs give exactly one equality with the symmetric zero
branch, namely S2. At that equality both are global because all other
candidates have been excluded. These facts prove the stated counts.

## Independent audit obligations

The direct replay `certificates/zero-boundary-exclusions-v1.json` additionally
checks the U=0 face on the two closed strips [.26639,.26641] and
[.29359,.29361]. It excludes weak (++--) chambers, asymmetric common
interference at least 1/2, and common ratios outside (9/25,2/3), using
8,581 Bernstein leaves. The checker rejects a false sign before using
the cover. Its source is `experiments/check_zero_boundary_exclusions.py`;
logs and process statistics are retained in the matching output directory.
This replay directly checks the main changed boundary hypothesis.

The argument reuses completed exact covers; it is not a fresh replay of
every old cover. The final audit must verify the cited U=0-compatible
predicates and their original certificates together. New seed certificates
check local nondegeneracy and transversality, but do not substitute for
the global exclusions above. Finite parameter-neighborhood sizes and a
global unequal phase atlas are separate outstanding obligations.
