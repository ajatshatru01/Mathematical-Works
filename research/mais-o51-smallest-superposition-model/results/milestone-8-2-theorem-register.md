# Milestone 8.2 — Theorem register and proof dependencies

**2026-12-24 · Verified as a dependency map.** This is the working index
for the [three source tasks](../PROBLEM.md) and the seven rules of the
[classification theorem](final-classification-theorem.md) after
[Milestone 7](milestone-7-completion.md) and the [8.1 reconciliation](milestone-8-1-reconciliation.md).
It preserves the frozen [numbered results](../THEOREMS.md),
[early graph](../LEMMA_GRAPH.md), [intermediate graph](../DEPENDENCIES.md)
and [historical obligations](../OPEN_PROBLEMS.md). The graph covers the
claims needed for the final statement, their implementation and cited
examples. A specialist certificate bundle is a leaf at its stated scope.
Its individual interval leaves and software imports remain in its own audit.

## Reading the graph

Every model assertion assumes independent inputs, $0<S<1$, $I,\lambda>0$
and real weights and biases unless restricted further. Put $q=1-S$,
$\mu=q/2$, $v=q/3-\mu^2$, $A=\min(1,I)v$, $z=w_1w_2$ and $t=|z|$.
An orbit identifies simultaneous sign reversal only. The word winner
means a global minimizer. Each row lists its immediate prerequisites.
Their transitive closure is the full graph at this resolution.

- **A** — verified analytical deduction, including inherited proofs.
- **C** — verified with exact computation and the cited analytical reduction.
- **I** — imported theorem or exact-operation premise. Application is conditional
  on its hypotheses. The underlying library implementations are unverified here.
- **E** — verified evidence only for the indicated instances or check.
- **D** — disproved claim. **U** — unverified extension. Neither supports a proof.

These labels distinguish provenance. Verification here checks how the
arguments fit together. A fresh proof audit is scheduled separately.
The following overview suppresses intermediate steps. The tables give
the precise edges.

```mermaid
flowchart TD
  M[Model and scalar bound] --> A[Axes and attainment]
  M --> G[72 stationary systems]
  A --> V[Exact minimum and inverse to physical weights]
  G --> V
  V --> W[Winning sets and labels]
  A --> T[Axis bound]
  T --> H[Disappearance]
  V --> H
  W --> E[Events and boundaries]
  H --> E
  C[Exact projection and lifting] --> P[Point and ray selection]
  E --> P
  A --> S[Sign and bias reductions]
  S --> O[Six ordered charts]
  O --> F[Complex isolation and finite counts]
  O --> B[Inverse point solver]
  C --> B
  W --> K[Physical multiplicities]
  F --> K
```

The direct all-sign proof can recover a whole winning set without knowing
in advance that it is finite. The extra isolation proof supplies finite
multiplicities and the uniform bound. Examples never prove coverage.

## Foundations and value selection

| ID | Status | Requires | Claim and scope | Direct evidence |
|---|---|---|---|---|
| LAW | A | - | T01–03. Product law, two moments, scalar decomposition, simultaneous reversal and swap with penalty divided by I and loss multiplied back by I. | [8.1 §1](milestone-8-1-reconciliation.md) |
| AXIS | A | LAW | T05. Optimal axis value A. Retained bias zero, dropped bias μ. Two axis orbits at I=1 and one otherwise. Both weights zero lose. | [8.1 §3](milestone-8-1-reconciliation.md) |
| SCALAR | A | LAW | T08 → T06 → T07. The scalar residual changes sign once off its dead plateau. Conditioning gives F ≥ f(α) ≥ v(1−α)₊², first strict for α positive and z nonzero. | [scalar T1](scalar-reduction-theorems.md) |
| EXIST | A | AXIS SCALAR | T04. The sublevel J ≤ A is nonempty and compact. This proves attainment before using stationarity at a winner. | [8.1 §2](milestone-8-1-reconciliation.md) |
| MOMENT | A | LAW | T16, T25, T31. Differentiate the squared moment at fixed interference before substitution. The resulting scalar loss has matching first derivatives at all corners. | [B3](directive-foundations-2026-11-28.md) [integral](../algebraic/unified_loss.py) |
| CHART | C | MOMENT | T21, rule 1. Both signs and the six closed codes per output cover every off-axis winner. The cleared denominator 12a³t⁵ is positive there. Each retained point is feasible. | [§§1–2](end-to-end-completeness-audit.md) [systems](../experiments/algebraic_candidates.py) [12 + 8 + 72 identities](../certificates/completeness-model-correspondence-v1.json) |
| MIN | A | EXIST CHART | Rule 2. The least of A and all feasible stationary values exists, is unique as a value and equals the true minimum m. A stationary solution alone gives no lower bound. | [§3](end-to-end-completeness-audit.md) [relation](../solver/critical_minimizer_graph.py) |
| RECOVER | A | MIN AXIS LAW | Rules 3, 7. Retain every point with value m, merge chart duplicates, restore the two physical signs and include optimal axes iff m=A. Undo any feature swap including original feature labels. | [rules 3, 7](final-classification-theorem.md) [§4](end-to-end-completeness-audit.md) |
| LABEL | A | RECOVER | Rule 4. Keep both physical corner codes, zero flags and magnitude ordering. A zero receives canonical plus. Distinct roots count once per orbit regardless of polynomial multiplicity. | [§5](end-to-end-completeness-audit.md) [physical predicates](../solver/critical_graph_events.py) |
| CELLS | I | - | A semialgebraic set admits finitely many connected smooth cells with piecewise differentiable paths. Projections and first-order definable sets over the reals are semialgebraic. | [use in the value proof](exact-algorithmic-classification.md) [§8](end-to-end-completeness-audit.md) |
| VALUES | A | CHART CELLS | T22. At fixed parameters each smooth extension has constant loss along each critical cell. Feasibility can only remove values. Strict critical-value descent terminates given exact decisions. | [finite search](exact-algorithmic-classification.md) |

## Disappearance and phase boundaries

| ID | Status | Requires | Claim and scope | Direct evidence |
|---|---|---|---|---|
| TAIL | A | AXIS SCALAR | T11. For λ ≥ A only optimal axes win, including equality by strictness off the axes. | [scalar T3](scalar-reduction-theorems.md) |
| CUT | A | MIN TAIL | Rule 6. Strict superposition iff m < A, exactly 0 < λ < C with C ≤ A. Empty set gives C=0. At positive C axes win, above C they win alone. Under swap C scales by I. | [8.1 §4](milestone-8-1-reconciliation.md) [threshold](../solver/critical_minimizer_graph.py) |
| LIMIT | A | CUT RECOVER EXIST | T27–28. At positive C, coexistence is equivalent to an attained off-axis threshold quotient. Without such attainment all winning sequences from below approach the axis set. | [threshold and compactness](milestone-5-finite-threshold.md) [uniform box](milestone-8-1-reconciliation.md) |
| TRIAL | A | LAW AXIS CUT | For I=1 the clipped opposite-weight trial gives C ≥ qS⁴(1/3+q/4) via its strict improvement interval. Equivalently the reconstruction beats v before adding a small penalty. | [trial proof](milestone-8-2-lemmas.md) [checks](../experiments/check_m8_2_identities.py) |
| PARTICIPATE | A | CUT TRIAL | For normalized I ≤ 1, C > 0 iff I exceeds the infimum of F₁/(v−F₂) over t>0, F₂<v. Equality gives C=0. TRIAL places the infimum strictly below one. | [cutoff](milestone-5-unequal-participation.md) [direct witness](milestone-8-2-lemmas.md) |
| SMALL | A | AXIS SCALAR | At normalized importance ≤ min(1/4, q²(1−√2/9)/(54v)) optimal axes alone win for all positive penalties. Apply swap for I>1. | [paired-input proof](milestone-5-unequal-participation.md) [ray shortcut](../solver/axis_ray_reduction.py) |
| EVENTS | A | LABEL CUT CELLS | Rule 5. Distinct non-axis ties, coexistence, interfaces, one-sided changes, exchanges and phase closures are semialgebraic. Retain all boundary sets even when named flags are false. Axis ties additionally use I=1 and m=A. | [§§6–7](end-to-end-completeness-audit.md) [predicates](../solver/critical_graph_events.py) [8.1 §4](milestone-8-1-reconciliation.md) |

## Structural reductions and finite winning sets

| ID | Status | Requires | Claim and scope | Direct evidence |
|---|---|---|---|---|
| BUDGET | A | LAW AXIS | At every off-axis winner the strictly positive penalty implies F₁+F₂ < v after bounding each importance below by min(1,I). Both scalar biases are live and separately optimal. | [ordered coverage](algorithmic-coverage-audit.md) |
| SLOPE | A | SCALAR BUDGET MOMENT | T09–10. For negative interference, each live stationary bias has positive interference-magnitude derivative. Network stationarity forces both signal derivatives strictly negative. | [scalar T2 and T3 preamble](scalar-reduction-theorems.md) |
| UNIQUE | A | SCALAR | T24. For strictly negative interference and positive signal the live stationary bias exists uniquely and minimizes the scalar loss, including interfaces. | [scalar T2](scalar-reduction-theorems.md) [B2](directive-foundations-2026-11-28.md) |
| BARRIER | A | MOMENT | Corrected T38 subset. Positive interference and b ≤ −α imply F > v for α>0. The corrected sum of squares has the factor q. | [correction](milestone-8-2-lemmas.md) [original code](../experiments/certify_positive_bias_structure.py) [cross-check](../experiments/check_m8_2_identities.py) |
| PEANO | A | SCALAR | T14. Positive to negative interference comparison for b+βμ ≥ −α²/(α+1), strict there if b < βS. No extension below this midpoint bound. | [kernel proof](corrected-peano-identity.md) |
| SIGN | C | BUDGET BARRIER PEANO SCALAR MOMENT | Positive interference cannot win. The residual comparisons use the unweighted budget, then coordinatewise improvements at fixed magnitudes transfer to any positive importances. | [residual cases](milestone-4-sign-exclusion.md) [checker](../experiments/check_positive_residual.py) [transfer](milestone-5-unequal-participation.md) |
| BIAS | A | SLOPE SIGN | Both off-axis winning biases are positive. A live nonpositive bias contradicts the derivative test under weight scaling. | [proof](opposite-global-bias-positivity.md) [identities](../experiments/check_opposite_global_bias_sign.py) |
| ORDER | A | SIGN BIAS BUDGET UNIQUE | Strong output is common. Weak output is mixed, common or affine. Both orientations, half-open seams and one ownership convention at equal magnitudes give six ordered charts. | [coverage](algorithmic-coverage-audit.md) |
| EQUAL | A | SIGN UNIQUE SLOPE | T39. Equal nonzero magnitudes at a winner force I=1 by variation at fixed interference. The converse is not assumed. | [fixed-t proof](unequal-importance-antipodal-exclusion.md) |
| COMPLEX | I | - | Constructible image theorem over the complex numbers. A constructible subset of the affine line is finite or cofinite. | [application to (1)](finite-minimizing-fibers.md) |
| SYSTEM | A | ORDER MOMENT AXIS | At a winner the scaled difference and first derivatives give equations (1), including matched seams. The affine case eliminates its centered bias and reverses the ratio. | [reduction](finite-minimizing-fibers.md) [identities](../certificates/finite-fiber-identities-v1.json) [code](../experiments/check_finite_fibers.py) |
| ISOLATE | A | SYSTEM COMPLEX | The complex ratio projection is finite. Each positive ratio has finite scale and bias sets. Apply the three scale limits in the two non-affine charts and the separate reversed-ratio argument in the affine chart. | [complex limits and affine argument](finite-minimizing-fibers.md) |
| FINITE | A | ISOLATE AXIS | For every admissible real triple the entire minimizing set is finite, including ties and disappearance. This says nothing about the dimension of losing stationary sets. | [finiteness](finite-minimizing-fibers.md) |
| BEZOUT | I | - | Affine Bézout bound on isolated complex roots of a square system by the product of total degrees, allowing other components. | [stated use](finite-minimizing-fibers.md) |
| BOUND | C | FINITE BEZOUT SYSTEM | At most 4+4(1568+384+343)=9184 physical quadruples. Isolation precedes degree counting. Sharpness is unverified. | [degree proof](finite-minimizing-fibers.md) [counts](../certificates/fiber-equation-audit-v1.json) [code](../experiments/audit_fiber_equations.py) |
| COUNT | A | FINITE LABEL | N distinct non-axis winning orbits give 2N configurations plus zero if m<A, otherwise two if I differs from one and four if I=1. | [8.1 §4](milestone-8-1-reconciliation.md) |

## Exact execution and assembly

| ID | Status | Requires | Claim and scope | Direct evidence |
|---|---|---|---|---|
| ALG | I | - | Exact rational and real-algebraic arithmetic, isolation, comparison, determinants, resultants and signs terminate correctly under ideal resources. Inputs name a distinct real root by index. | [input contract](final-classification-theorem.md) [§8](end-to-end-completeness-audit.md) |
| COLLINS | I | - | Imported delineability criterion on connected sign-invariant parent cells, applied to specialized degrees and nonzero polynomials. | [Jovanović and de Moura, Definition 2 and Theorem 2 as cited](algorithmic-coverage-audit.md) |
| PROJECT | A | ALG COLLINS | Coefficients handle degree loss and nullification. Principal subresultants with derivatives and pairs of possible reducta control root counts and coincidences. Retain every real section and sector. | [projection audit](algorithmic-coverage-audit.md) [implementation](../solver/threshold_cells.py) |
| DECIDE | A | PROJECT | Quantifier truth is aggregated across entire stacks after fixing algebraic prefixes. Keep the projection tower and cell indices. Unknown results cannot certify exclusion. | [§8](end-to-end-completeness-audit.md) [events](../solver/exact_event_cells.py) [cells](../solver/exact_graph_cells_v2.py) [fallback](../solver/exact_real_decision.py) |
| POINT | A | DECIDE LABEL | For each algebraic triple, the full 72-system graph gives exact value, all physical minimizers and labels by lifting. This direct graph route does not require a sign exclusion. | [graph](../solver/critical_minimizer_graph.py) [theorem](final-classification-theorem.md) |
| INVERSE | C | ORDER SLOPE CHART | At a winning off-axis root D,N > 0 and both signal factors are negative. Inverse equations reconstruct feasible stationary points with correct value in all weak chambers. | [coverage](algorithmic-coverage-audit.md) [radial identity](inverse-event-transport.md) [check](../experiments/check_inverse_event_transport.py) [receipt](../certificates/inverse-event-transport-v2.json) |
| FAST | A | INVERSE VALUES DECIDE RECOVER SMALL TAIL | The V3 inverse point path may use proved axis tests, otherwise descends through values and recovers entire equal-value sets. Success of optional proposal generation is unnecessary. | [entry](../solver/mais_classify_v3.py) [dispatch](../solver/mais_classify.py) [axis test](../solver/mais_exact_v3.py) [selector](../solver/inverse_critical_selector_v2.py) [sets](../solver/algebraic_fiber_v2.py) |
| RAY | A | DECIDE EVENTS SMALL | For fixed algebraic S,I the V4 driver merges all positive sections and sectors, including persistent events and full left, at and right data. The small-importance shortcut uses SMALL. | [graph](../solver/critical_graph_ray.py) [queries](../solver/exact_classification_query.py) [merge](../solver/complete_exact_ray_v4.py) [boundary contract](../solver/classification_contract.py) |
| TASK1 | A | EXIST | Every admissible triple admits a global minimizer. | [task 1](../PROBLEM.md) [proof](milestone-8-1-reconciliation.md) |
| TASK2 | A | POINT COUNT BOUND SIGN BIAS CELLS | All minimizers, labels, signs, biases, value and finite multiplicities over the real domain, executable for algebraic inputs. | [rules 1–4, 7](final-classification-theorem.md) [strengthening](milestone-7-completion.md) |
| TASK3 | A | EVENTS RAY COUNT LIMIT PARTICIPATE | Exact disappearance, coexistence and internal phase predicates over the real domain. Ordered exact refinements for fixed algebraic S,I. No classification at zero penalty. | [rules 5–7](final-classification-theorem.md) [boundary conventions](milestone-8-1-reconciliation.md) |

## Refinements and checks with narrower scope

| ID | Status | Requires | Claim and scope | Direct evidence |
|---|---|---|---|---|
| STRICT | C | ORDER SLOPE | Unequal magnitudes in the strict common/common and mixed-weak interiors give positive definite physical Hessians at winners. | [joined proof](intermediate-singularity-bands.md) [transverse result](interior-transverse-regularity.md) [sparse part](sparse-corner-exclusions.md) [coverage](../certificates/hybrid-join-complete.json) |
| AFFINE | C | ORDER SLOPE | No singular affine-weak winner, including the activation seam. | [reduction](affine-singularity-reduced-proof.md) [near-axis part](near-axis-singularity-exclusion.md) [completion](affine-singularity-exclusion-complete.md) |
| SYMMETRIC | C | ORDER EQUAL | No singular equal-magnitude off-axis winner. | [exclusion](symmetric-singularity-exclusion.md) |
| SEAM | E | ORDER | At the specified algebraic input with S=4/5 a mixed/common winner has nullity one and two sign-related configurations. | [witness](singular-interface-winner.md) [box](../certificates/singular-interface-winner-v1.json) |
| MERGERS | E | AXIS | Four certified stationary merger examples lose to an axis. | [cases](stationary-branch-mergers.md) |
| TEN | E | AXIS ORDER | At the isolated equal-importance sparse exchange, two symmetric and four asymmetric configurations coexist with four axes. | [exchange](milestone-4-sparse-exchange.md) |
| CASES | E | LABEL CUT | Five fixed cases, half-slice, anchor and low ray give separate comparisons. Low-ray exchange has four configurations, activation two. | [comparisons](established-case-reconciliation.md) [replay](milestone-7-export-audit.md) |
| DRIVER | E | SMALL RAY | Assembled ray at (3/5,1/50) uses the axis shortcut, gives two configurations and C=0. | [driver report](../certificates/completeness-assembled-ray-v1.json) [audit](../certificates/end-to-end-completeness-audit-v1.json) |
| REPLAY | E | - | M7 receipt covers 109 distinct successful jobs. Coverage and inequality checks have different roles. | [scope](milestone-7-export-audit.md) [receipt](../certificates/milestone-7-export-audit-v1.json) [completion](../certificates/milestone-7-completion-v1.json) [check](../experiments/check_m7_completion.py) |
| SPOT | E | MOMENT | 142 rational input comparisons and negative controls support the objective translation. | [protocol](milestone-8-1-reconciliation.md) [script](../experiments/check_m8_1_objective.py) |

## Excluded claims

| ID | Status | Requires | Claim and scope | Direct evidence |
|---|---|---|---|---|
| COERCIVE | D | LAW | Global coercivity fails along (0,0,−n,−n). | [counterexample](milestone-8-1-reconciliation.md) |
| FREEBIAS | D | AXIS | Free dropped bias at a minimizing axis contradicts the strictly positive mean. | [counterexample](milestone-8-1-reconciliation.md) |
| PRINTED | D | BARRIER | The printed T38 equality for the single active double corner omits q. | [original](positive-sign-bias-structure.md) [correction](milestone-8-2-lemmas.md) |
| ALLREGULAR | D | SEAM | Universal nonsingularity fails at the seam example. | [counterexample](singular-interface-winner.md) |
| BENCH | U | - | Unrestricted general-selector performance and agreement on the (3/5,9/10) ray remain optional and unrun. | [scope](milestone-7-completion.md) |
| CENSUS | U | - | No exhaustive geometric catalogue of singular seams or minimal three-dimensional table is asserted. | [exceptions](milestone-7-exceptional-case-audit.md) [scope](milestone-7-completion.md) |

## Reconciliation and remaining review

**Endpoint dependency in LIMIT.** Write R for the unpenalized loss of a
fixed off-axis tuple. Its axis tie occurs at (A−R)/(2t²). At C>0 a
non-axis winner there attains the largest such quotient, and conversely
attainment at C gives coexistence by CUT. The box in EXIST works for
every positive penalty at fixed S,I. Any sequence of winners as λ rises
to C has convergent subsequences. Passing optimality against each fixed
competitor to a limit gives a winner at C. If every such winner is an
axis, a subsequence at positive distance from the optimal axes is
impossible. This uses no smooth continuation of minimizing branches.

1. **Separate existence from bounds on known winners.** The historical
   T23 box used bias stationarity. EXIST uses the competitive sublevel directly.
   T04 therefore needs neither T10 nor the solver. T11 is the global tail
   bound, distinct from the local cubic estimates T17–19.
2. **Separate selection from acceleration.** T32 and the older half-slice
   route through T36 are historical evidence. For an algebraic point the
   direct route is POINT. The V3 inverse implementation additionally uses FAST.
   The proof of EVENTS quantifies over full winning sets. The V4 ray uses
   the full graph outside SMALL. An example, a tie between sign copies,
   or a cut in a projection is insufficient to infer a phase boundary.
3. **Separate proof dependencies from test evidence.** T30 is a restricted
   competitor. The fixed global result T42 relies on the independent cover.
   The streamlined TRIAL supplies the witness for participation. No sparse
   asymptotic, local expansion, numerical optimizer or sampled phase diagram
   is needed for these universal conclusions.
4. **Resolve two source issues.** Use BARRIER in place of the printed
   equality. The [early inverse construction](exact-algorithmic-classification.md)
   also cites a factored stationary-map file outside the frozen export.
   INVERSE uses the shipped transport proof instead. Its identities routine
   checks both bias derivatives where present and the radial identity
   for all three weak chambers. Its two event roots alone would be
   insufficient. Preserve the original record for provenance.

**Review order.** In 8.3 assemble TASK1–3 with the input and counting
conventions above. In 8.4–8.7 check the inequalities behind SIGN,
the inverse denominators, the strict endpoint and tie predicates, the
complex asymptotics before Bézout, and the seam exclusions. In 8.8 check
the imported hypotheses, especially COLLINS under degree loss and
nullification, and the correspondence of exact arithmetic to the code.
The M7 receipt does not assert a fresh replay of every imported lemma.
External review, novelty, practical general runtime and full Lean
verification are outside this register.

**Reproduction.** From the problem directory run
`python -B experiments/check_m8_2_identities.py` and
`python -B experiments/check_m8_2_dependencies.py`.
The second command checks the [machine-readable graph](../certificates/milestone-8-2-dependencies-v1.json)
against these tables and the source hashes. Its negative controls test
the graph and evidence checks. Mathematical implication still requires
reading the cited proofs.
