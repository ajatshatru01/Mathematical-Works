# 9.13 — Chart equations, fixed ratios and the projection criterion

**Verified in Lean with the scope below.** This continues the
[initial report](milestone-9-13-progress.md) and addresses sections 1 and 2
of the [isolation audit](../results/milestone-8-7-isolation-audit.md).
Global finiteness remains unverified until the ratio pole is excluded.

## Source correspondence

All physical results take $0<S<1$, $I>0$, $\lambda>0$ and the original
four real coordinates with unrestricted biases. Write $q=1-S$,
$v=q/3-q^2/4$. A minimum level is an attained global minimum of this loss.

1. [ChartMoments](MaisO51/ChartMoments.lean) uses $x>0$, $T>0$,
   $h=1-bT$. For the affine extension set $d=h-1+q(1-x)/2$.
   Then $A=v(x^2+1)+d^2$ and $B=2vx-qd$. The common and mixed
   corrections in `chartA` and `chartB` are exactly the two differences
   in section 1 and their $x$ derivatives. `chart_formula` checks the
   polynomial identities for every nonzero real $x$. `chart_values`
   identifies them with the joint moments under the closed corner tests.
2. `chart_bias_transfer` applies the equality of the first derivatives
   of the truncated and chamber formulas along $u\mapsto(x,-1,1-u)$.
   `chart_deriv` differentiates $A-TB$ and obtains $-E$. This uses
   closed chambers, including the two transition knots. The two local
   minimum conditions follow separately by varying each bias at a
   global minimizer. The second comparison cancels the positive $I$.
3. `ordered_level` gives $r,T>0,h,k$ with physical reconstruction,
   $E_1=E_2=P_0=Q_0=0$ and $C=(1+I)q/3-m$. The ratio is always
   strong over weak. For the affine branch we retain $k$ and its linear
   equation. `affine_centered` proves the reduction in value after
   centering. The affine case of `no_scale_pole` uses the adjusted
   coefficient $C-I(q/2)^2=q/3+Iv-m$. A later passage to the
   reciprocal affine ratio must account for this convention.
4. `chart_level_complex` maps all four equations to the complex field.
   [LevelFibers](MaisO51/LevelFibers.lean) takes the entire set of
   solutions at $r\ne0$, including losing continuations and solutions
   outside chamber inequalities. `chart_bias_finite` allows the common
   cubic to drop degree. `finite_scale_slice` takes a product of
   two finite bias sets. `finite_ratio_slice` unions over scales.
5. `finite_ordered` projects a superset onto real configurations, using
   the exact reconstructed tuple for each actual winner. `reverse_rep`
   maps the opposite feature order to the dual parameters by exchanging
   features and reversing both weights. The map is an involution and
   preserves the positive-first-weight convention. The weak order
   includes equality. The two finite sets can overlap.
   `finite_from_projections` invokes the 9.12 bijection to include axes
   and both signs.

## Direct algebraic proof of fixed-ratio finiteness

[Pole](MaisO51/Pole.lean) replaces the cofinite projection and subsequence
steps by an implication valid for every infinite subset of the complex
line. Select an injective sequence $f$ and use germs at an ultrafilter
extending the cofinite filter on the natural numbers. This quotient is a
field. `seq_trans` proves that no nonzero univariate polynomial with
complex coefficients vanishes at the germ. A polynomial has finitely
many roots and the injective sequence hits each at most once.

Apply this to the pointwise inverse sequence, which is also injective
even if one term is zero. Evaluate the polynomial ring at that germ,
localizing at the ideal of polynomials vanishing at zero. Every inverted
denominator maps to a unit. Mathlib supplies a dominating valuation ring
by `IsLocalRing.exists_factor_valuationRing`. The variable is in the
maximal ideal and the homomorphism is local. Hence the valuation of the
inverse germ is strictly below one. The original germ has valuation
above one. Every nonzero complex constant maps to a unit. This is
`seq_pole`. Choice enters through the sequence, ultrafilter and valuation
ring. No assumption of an Archimedean value group is needed.

[FixedScale](MaisO51/FixedScale.lean) fixes any nonzero complex $r$.
If the set of scales were infinite, choose an injective sequence of
scales and witnesses in the complex locus. `transport_level` transfers
the pointwise equations to germs. Write $|u|$ for the multiplicative
valuation. We now have $|T|>1$.

* In the common equation the cubic coefficient has valuation $|T|$
  because $x$ is a nonzero constant and $|x+T|=|T|$. All other
  coefficients have valuation at most $|T|$. Thus $|H|\le1$ by
  `cubic_bound`, and the common $B$ is bounded by one.
* With a common second row both terms of $Q_0$ are bounded while
  $|2CT|>1$. With an affine second row eliminate its bias from $Q_0$
  first. Both coefficients used here are strictly positive by the two
  axis comparisons from `level_bounds`, even at coexistence.
* With a mixed second row the exact quadratic expression
  `mixed_B_identity` has leading coefficient $q^2/2$. The cross
  equation first forces $|K|>1$, then $|K|^2=|T|$. The term
  $q^2TK$ in the mixed bias equation strictly dominates all the
  others, including its linear term in $T$. This contradicts the
  ultrametric inequality.

Thus `finite_scales` and `finite_fixed_ratio` apply for every nonzero
complex ratio and every admissible input at its winning level.

## Remaining implication

`NoRatioPole` excludes simultaneous germ solutions with $|r|>1$
and trivial valuation on nonzero complex constants. It is a proposition,
not an assumption added to the physical model. `projections_of_no_pole`
proves that it suffices for finite projection by applying `seq_pole`
to the ratio coordinate. `isolated_clearing` then allows any locus
agreeing with these equations away from ratio zero. `winners_finite_of_no_pole`
gives the corresponding conditional physical result. The pole exclusion
itself still needs a proof. In particular, the nine previously verified
contradictions do not certify their own exhaustiveness.

## Reproduction

From the problem directory, use the 9.12 build as `$prefix` and
the initial 9.13 build as `$base` from the [previous instructions](milestone-9-13-progress.md).
The [driver](../experiments/run_m9_13_charts.py) verifies the parent receipt,
then compiles the four additions. The [checker](../experiments/check_m9_13_charts.py)
validates the [fixed-ratio receipt](../certificates/milestone-9-13-fixed-v1.json)
including all 66 declarations and 41 theorems. It tests 11 deleted clauses,
a proof placeholder, an unauthorized axiom and four truncated transcripts.
The standard Lean foundations allowed are `propext`, `Classical.choice`
and `Quot.sound`. No external mathematical assumptions are added.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_13_charts.py --prefix $prefix --base $base
if ($LASTEXITCODE) { throw "Fixed ratio build failed" }
& $py -B -X utf8 experiments/check_m9_13_charts.py --prefix $prefix --base $base --run-dir $run
if ($LASTEXITCODE) { throw "Fixed ratio audit failed" }
```
