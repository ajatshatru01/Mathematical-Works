# Milestone 9.4 | Scalar reduction and symmetries

**Verified.** [Reduction.lean](MaisO51/Reduction.lean) proves
`MaisO51.symmetry_target : MaisO51.SymmetryTarget`. Together with the
[probability proof](MaisO51/Probability.lean), this verifies the first
two conjuncts of [MasterStatement](MaisO51/Targets.lean). Attainment,
winner classification, disappearance and the phase diagram remain
**unverified in Lean** at this stage.

## Original expectation and its scalar form

The [question](../PROBLEM.md) specifies $0<S<1$, $I,\lambda>0$,
and unrestricted real weights and biases. The [model](MaisO51/Model.lean)
encodes the joint expectation and the external penalty. The following
comparison uses [§§1–2 of the master theorem](../results/milestone-8-10-master-theorem.md)
and the [conditional scalar definition](../results/scalar-reduction-theorems.md).
We use $r$ for the signed cross coefficient to distinguish it from
a Lean configuration `z`.

| Source expression | Lean correspondence and hypotheses |
|---|---|
| $H_a(s)=\mathbb E[(X-(aX+s)_+)^2]$ | `conditionalLoss S a s` integrates against the marginal. It includes the atom at zero. |
| $F_S(a,r,b)=\mathbb E[(X-(aX+rY+b)_+)^2]$ | `scalarLoss S a r b` integrates against the product. `scalar_condition` conditions on $Y$, yielding the integral of $H_a(b+rY)$. All three coefficients are real, including zero. |
| $a=w_1^2,\ c=w_2^2,\ r=w_1w_2$ | `cross_square` gives $r^2=ac$. The first error uses $a,r,b_1$ by definition. `second_scalar` uses the other integration order with the same law, giving $c,r,b_2$. No assumption that the errors coincide is needed. |
| $J_p=F_S(a,r,b_1)+I F_S(c,r,b_2)+2\lambda ac$ | `loss_scalar` uses both integrability proofs from 9.3 before splitting the integral. The hypothesis is just $0<S<1$. `loss_penalty` separates the zero-penalty baseline and $2\lambda r^2$. |
| Simultaneous weight reversal | `loss_flip` preserves both squares and the signed product, and fixes both biases. The identity holds for all parameters, including both axes. |
| Exchange of the outputs | `loss_exchange` proves $J_p(z)=I J_{S,1/I,\lambda/I}(\tau z)$, swapping both weights and biases. `RayDomain` supplies $0<S<1$ and $I>0$ for division. `exchange_twice` gives the inverse. |

`symmetry_target` specializes the two identities to every admissible
parameter and every physical configuration, in the exact order of the
9.2 target. The unrestricted scalar and exchange identities also cover
the auxiliary case $\lambda=0$. They do not change `Admissible`.

## Normalization and equality cases

Let $M=\max(1,I)$ and $j=\min(I,1/I)$. For $I>0$, `normalized_formula`
gives $p'=(S,j,\lambda/M)$. The map `orderedConfig` is the identity
for $I\le1$ and exchanges features for $I>1$. Write $T$ for this map.
`ordered_twice` uses the **original** $I$ both times. At $I=1$ we keep
the original order and never identify distinct feature-swapped orbits.

| Result | Lean check |
|---|---|
| Admissibility of the normalized triple and $j\le1$ | `normalized_domain` |
| Penalty and loss scale by $M$ | `penalty_normalized` and `loss_normalized` prove the two identities separately. |
| Axis membership and $A(S,I)=M A(S,j)$ | `ordered_axis` and `axisValue_normalized`. The latter concerns the defined axis benchmark. Its optimality is due in 9.6. |
| $z$ wins at $p$ iff $Tz$ wins at $p'$ | `winner_normalized` transports every comparator using the involution and cancels $M>0$. |
| A minimum of $Mm$ at $p$ iff a minimum of $m$ at $p'$ | `minimum_normalized` transports witnesses in both directions for every real $m$. This equivalence does not assume or prove existence. |

## Two-way off-axis coordinates

`SignedPoint` carries $(\sigma,a,t,b_1,b_2)$. `ChartValid` requires
$\sigma\in\{-1,1\}$ and $a,t>0$, leaving both biases free. The two maps are

$$
\Phi(x)=(\sqrt a,\sigma t/\sqrt a,b_1,b_2),\qquad
C(z)=(\mathrm{sign}(r),w_1^2,|r|,b_1,b_2).
$$

* `chartMap` is $\Phi$ and `chartCoords` is $C$. The latter assigns sign
  $+1$ at zero only to define a total function. `chart_valid_iff` proves
  validity exactly when $r\ne0$, excluding both axes.
* `chart_range`, `chart_cross` and `chart_signals` prove $w_1>0$,
  $r=\sigma t$, $w_1^2=a$ and $w_2^2=t^2/a$ on valid inputs. The
  denominators are nonzero because $a>0$.
* `coords_after_map` proves $C(\Phi(x))=x$. `map_after_coords` gives
  $\Phi(C(z))=z$ when $w_1>0$. `coords_flip` and `chart_orbit` give
  recovery up to simultaneous weight reversal for every off-axis point.
  `chart_unique` proves that a valid $x$ represents $z$ iff $C(z)=x$.
* `chart_loss` gives
  $F_S(a,\sigma t,b_1)+I F_S(t^2/a,\sigma t,b_2)+2\lambda t^2$.
  No sign exclusion or bias restriction is used.
* `chart_smooth` proves infinite differentiability of the four output
  coordinates at each $a>0$ for fixed $\sigma$. `sheetInverse` uses
  $t=\sigma w_1w_2$ on that sheet. `sheetInverse_chart` verifies its
  values and `sheetInverse_smooth` proves smoothness of this polynomial
  extension. No smoothness across a sign switch is required.

## Boundary checks

Two false variants are **disproved** by exact examples. For $I=3$,
$\lambda=2/3$ and weights $(2,-3)$ the original penalty is $48$.
Leaving the normalized penalty parameter unchanged and multiplying
the result by $M=3$ would give $144$. With $a=4,t=6$ and
$\sigma=-1$, removing the sign from $\Phi$ gives $(2,3)$ instead
of $(2,-3)$. Their products are opposite, so no simultaneous flip
can equate them. At $t=0$ the signed coordinates are invalid, while
the scalar and symmetry identities still apply.

## Reproduction

From this problem directory with the pinned shared Lake environment,

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_4_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_4_reduction.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Reduction audit failed" }
```

The [runner](../experiments/run_m9_4_lean.py) rebuilds six dependencies
and the reduction with warnings treated as errors. Each compiler has
its own output, errors, sampled resource log and exit record. The
[checker](../experiments/check_m9_4_reduction.py) replays the
[9.3 receipt](../certificates/milestone-9-3-probability-v1.json) on
the same build and compares the [9.4 receipt](../certificates/milestone-9-4-reduction-v1.json).
It checks 40 named declarations including 31 theorems. The 30 new
negative controls cover 24 missing clauses, a wrong penalty scale,
a missing sign, a placeholder, two disallowed axiom reports and an
omitted audit entry. These source and transcript checks supplement
the Lean proofs and the mathematical comparison above.

`#print axioms` permits propositional extensionality (`propext`), quotient
soundness (`Quot.sound`) and classical choice (`Classical.choice`).
This is a proof about real-valued functions. No effective solver is
claimed. The next step is 9.5, the scalar branches, their minima,
strictness and all equality cases.
