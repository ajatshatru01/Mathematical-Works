# P1 · Manuscript claim matrix

Use the domains, symbols, version and endpoint conventions in the [scope record](P1.md). Each line gives the required parent claims and a proof location. The check column points to receipts or executable checks. Analytical deductions can share a supporting check without being proved by that program. The [audit receipt](../certificates/adversarial-audit-7b2301d.json) records the polygon checks and rerun coverage.

**Status key** — A means verified by an analytic argument under its dependencies. C means verified using computer assistance under the stated assumptions. I denotes an imported mathematical or arithmetic premise whose implementation is unverified here. E denotes verified evidence only at the indicated historical, example or record scope. D means disproved and U means unverified. These statuses describe internal evidence. All novelty and literature comparisons remain open for P2.

T1–T6 refer to the proposed paper numbering. TASK1–TASK3 correspond to the local question. Cases depend on the core, never conversely. Optional and historical results cannot be used silently in the main proof. The 61 source identifiers from [8.2](../results/milestone-8-2-theorem-register.md) are retained with the [8.10](../results/milestone-8-10-master-theorem.md) revisions and added manuscript claims. The parent column is the reviewed manuscript dependency list.

## T1

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| LAW | A | - | Independent mixture, moments and reversal as in the scope. Swapping divides importance and penalty by I after normalizing and multiplies the minimum back by I. | [model](../results/milestone-8-1-reconciliation.md) | [spot](../experiments/check_m8_1_objective.py) | Keep the bias pair in the swap. |
| AXIS | A | LAW | Optimal axis cost A. Active squared weight 1 and bias 0, dropped bias μ. Both axes win at equality of importance if m=A. | [model](../results/milestone-8-1-reconciliation.md) | [coverage](../certificates/milestone-8-4-coverage-v1.json) | The two-zero-weight point loses. |
| SCALAR | A | LAW | At signal α≥0 the scalar lower envelope is v(1−α)² up to 1 and q(α−1)²/[3(α+1)²] above 1. Nonzero interference makes the bound strict for positive signal. | [scalar](../results/scalar-reduction-theorems.md) | [coverage](../certificates/milestone-8-4-coverage-v1.json) | Treat α=0 before division and the dead plateau separately. |
| EXIST | A | AXIS SCALAR | The sublevel through A is compact for fixed interior parameters and the minimum is attained. | [cover](../results/milestone-8-4-coverage-audit.md) | [coverage](../certificates/milestone-8-4-coverage-v1.json) | No uniform claim at S=0 or 1. |
| TASK1 | A | EXIST | Every admissible real triple admits a global minimizer. | [master](../results/milestone-8-10-master-theorem.md) | [assembly](../certificates/milestone-8-10-assembly-v1.json) | Use the full physical domain. |

## T2

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| MOMENT | A | LAW | F=q/3+U−∂αU for the squared prediction moment U at fixed signed interference and bias. The physical error is C¹ across corners. | [cover](../results/milestone-8-4-coverage-audit.md) | [polygon](../experiments/audit_polygon_loss.py) | Differentiate before substituting a signal. |
| CHART | C | MOMENT | Two signs times six closed scalar codes per output give 72 joint choices. Stationarity with D=12a³t⁵ contains every off-axis winner and records the actual loss of every retained root. | [cover](../results/milestone-8-4-coverage-audit.md) | [coverage](../certificates/milestone-8-4-coverage-v1.json) [polygon](../experiments/audit_polygon_loss.py) | Require a,t>0. Overlapping seam descriptions are legal. |
| MIN | A | EXIST CHART | The least of A and all feasible stationary values gives m, including when there are no off-axis candidates. | [selection](../results/milestone-8-5-selection-audit.md) | [select](../certificates/milestone-8-5-selection-v1.json) | No assumption of isolated losing critical points. |
| RECOVER | A | MIN AXIS LAW | Keep all candidates at m and axes exactly at m=A. Lift to both signs and deduplicate closed chart overlaps. | [selection](../results/milestone-8-5-selection-audit.md) | [select](../certificates/milestone-8-5-selection-v1.json) | Never divide by an axis coordinate. |
| LABEL | A | RECOVER | Physical corner signs, zeros and magnitude order label every orbit. Canonical zero is plus. | [master](../results/milestone-8-10-master-theorem.md) | [pred](../certificates/milestone-8-6-predicates-v1.json) | Different orbits may share labels. |

## T3

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| BUDGET | A | LAW AXIS | Off-axis winners satisfy F₁+F₂<v by positivity of the penalty and division by min(1,I). | [selection](../results/milestone-8-5-selection-audit.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | Does not cover zero penalty. |
| BARRIER | A | MOMENT | For α,β>0 and b≤−α, positive interference gives F>v by corrected T38. | [correct](../results/milestone-8-2-lemmas.md) | [ident](../experiments/check_m8_2_identities.py) [reduce](../certificates/milestone-8-5-reductions-v1.json) | The factor q in the corrected identity is essential. |
| PEANO | A | SCALAR | Changing +β to −β and translating b by βq does not worsen loss when b+βμ≥−α²/(α+1). | [peano](../results/corrected-peano-identity.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | Apply strictness only on its proved domain. |
| SIGN | C | BUDGET BARRIER PEANO SCALAR MOMENT | Every winning off-axis product is negative, using the 16 residual checks and coordinatewise improvement. | [selection](../results/milestone-8-5-selection-audit.md) [sign](../results/milestone-4-sign-exclusion.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | An unweighted net gain alone would not suffice. |
| SLOPE | A | SCALAR BUDGET MOMENT | For negative interference at an off-axis winner, each derivative in t is positive and each signal derivative is negative. | [scalar](../results/scalar-reduction-theorems.md) [selection](../results/milestone-8-5-selection-audit.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | Bias stationarity and liveness are required. |
| UNIQUE | A | SCALAR | Positive signal with negative interference has one live minimizing bias. | [bias](../results/directive-foundations-2026-11-28.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | No positive-interference uniqueness claim. |
| BIAS | C | SLOPE SIGN | Both winning off-axis biases are positive. | [biaspos](../results/opposite-global-bias-positivity.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | Include bias zero in the exclusion. |
| ORDER | A | SIGN BIAS BUDGET UNIQUE | The stronger output is common. Its partner is common, mixed or centered affine in one of two orientations. | [selection](../results/milestone-8-5-selection-audit.md) | [inverse](../certificates/milestone-8-5-inverse-v1.json) [filters](../certificates/milestone-8-5-filters-v1.json) | Keep just one orientation at equal magnitudes. |
| EQUAL | A | SIGN UNIQUE SLOPE | Equal nonzero winning magnitudes force I=1 by the fixed-product derivative (1−I)Fα. | [equal](../results/unequal-importance-antipodal-exclusion.md) | [reduce](../certificates/milestone-8-5-reductions-v1.json) | Necessity only. |

## T4

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| TAIL | A | AXIS SCALAR | Only optimal axes win for λ≥A. | [cut](../results/milestone-8-6-disappearance-audit.md) | [threshold](../certificates/milestone-8-6-threshold-v1.json) | Strictness holds even at A. |
| CUT | A | MIN TAIL | There is a unique cutoff C with strict improvement exactly on (0,C). C is the larger of zero and sup (A−L₀)/(2t²) over t>0. C(S,I)=M C(S,j). | [cut](../results/milestone-8-6-disappearance-audit.md) | [threshold](../certificates/milestone-8-6-threshold-v1.json) | Allow the empty improvement set. |
| LIMIT | A | CUT RECOVER EXIST | At C>0 coexistence means attainment of the off-axis supremum. Otherwise all winners approach the axis set from below. | [cut](../results/milestone-8-6-disappearance-audit.md) | [boundary](../certificates/milestone-8-6-boundary-v1.json) | Do not infer an off-axis tie from the supremum alone. |
| STRICTCUT | A | LIMIT TAIL LAW | At a positive normalized cutoff without coexistence, C(S,j)≤(j−q)v/2. Always 0≤C(S,I)<A. | [cut](../results/milestone-8-6-disappearance-audit.md) | [boundary](../certificates/milestone-8-6-boundary-v1.json) | Take the sequence limit before shrinking the target interval. |
| TRIAL | A | LAW AXIS CUT | C(S,1)≥qS⁴(1/3+q/4)>0 by the clipped symmetric trial. | [correct](../results/milestone-8-2-lemmas.md) | [polygon](../experiments/audit_polygon_loss.py) | A lower bound only. |
| SMALL | A | AXIS SCALAR | For j≤min(1/4,q²(1−√2/9)/(54v)) only optimal axes win at positive penalties. | [part](../results/milestone-5-unequal-participation.md) | [threshold](../certificates/milestone-8-6-threshold-v1.json) | Include equality and both orders. |
| PARTICIPATE | A | CUT TRIAL SMALL | C>0 iff j>I*(S), the infimum of F₁/(v−F₂) over t>0 and F₂<v in normalized order. 0<I*<1. | [part](../results/milestone-5-unequal-participation.md) [master](../results/milestone-8-10-master-theorem.md) | [threshold](../certificates/milestone-8-6-threshold-v1.json) | No optimization theorem at λ=0 is needed. |

## T5

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| COMPLEX | A | - | A one-coordinate projection of the complex constructible relaxation is finite or cofinite by elimination. | [isolate](../results/milestone-8-7-isolation-audit.md) | [equations](../certificates/milestone-8-7-equations-v1.json) | Apply over the complex field with ratio nonzero. |
| SYSTEM | C | ORDER MOMENT AXIS | Stationary zeros at the winning level satisfy the relaxed common, mixed or affine systems after rescaling. | [isolate](../results/milestone-8-7-isolation-audit.md) | [equations](../certificates/milestone-8-7-equations-v1.json) | Ratio stationarity may be dropped only for this upper bound. |
| ISOLATE | C | SYSTEM COMPLEX | At each positive ratio the complex fiber is finite. Nine dominant systems exclude escape of the ratio. Each physical root is complex isolated. | [isolate](../results/milestone-8-7-isolation-audit.md) | [escape](../certificates/milestone-8-7-escape-v2.json) [balances](../experiments/audit_polygon_isolation.py) | Use exact v2 coefficients and the log-subsequence argument. |
| FINITE | A | ISOLATE AXIS | Every winning fiber is finite for fixed admissible parameters. | [isolate](../results/milestone-8-7-isolation-audit.md) | [degree](../certificates/milestone-8-7-count-v1.json) | No assertion about all losing roots. |
| BEZOUT | I | - | Isolated complex zeros of a square system are bounded by the product of total degrees. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [degree](../certificates/milestone-8-7-count-v1.json) | Verify the complex isolated-root hypothesis, including singularities. |
| BOUND | C | FINITE BEZOUT SYSTEM | Contributions 300+240+100 give at most 640 off-axis sign orbits and at most 1,284 physical winners. | [isolate](../results/milestone-8-7-isolation-audit.md) | [degree](../certificates/milestone-8-7-count-v1.json) [balances](../experiments/audit_polygon_isolation.py) | Mixed has four lifts. Common/common needs one assignment. |
| COUNT | A | FINITE LABEL | The physical count is twice the sum of the off-axis orbit count and the number of winning axis families. | [master](../results/milestone-8-10-master-theorem.md) | [cases](../certificates/milestone-8-9-fixed-v1.json) | Exchange of unequal magnitudes can add an orbit. |

## T6

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| CELLS | I | - | Real semialgebraic sets admit projection and finite smooth cell decompositions. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [projection](../certificates/milestone-8-8-projection-v1.json) | Apply only after replacing rational guards by sign-safe polynomials. |
| EVENTS | A | LABEL CUT CELLS | Interface, one-sided activation, exchange and coexistence are semialgebraic predicates. Use physical closure for axis incidence. | [master](../results/milestone-8-10-master-theorem.md) [cut](../results/milestone-8-6-disappearance-audit.md) | [pred](../certificates/milestone-8-6-predicates-v1.json) | Persistent ties can lack an exchange. |
| ALG | I | - | Exact arithmetic, isolation and comparison of real algebraic numbers are assumed for execution. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [arithmetic](../certificates/milestone-8-8-arithmetic-v1.json) | Library correctness and practical resources remain unverified. |
| COLLINS | A | - | Connected sign-invariant parents with the specialized projection data admit ordered root sections. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [projection](../certificates/milestone-8-8-projection-v1.json) | Use the direct pivot proof, including degree drops. |
| PROJECT | A | ALG COLLINS | Coefficients and specialized gcd pivots maintain sign-invariant stacks through nullifications and repeated roots. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [projection](../certificates/milestone-8-8-projection-v1.json) [lifting](../certificates/milestone-8-8-lifting-v1.json) | Check all possible surviving degrees. |
| DECIDE | A | PROJECT | Evaluate quantified formulas over every section and sector after exact specialization of fixed inputs. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [lifting](../certificates/milestone-8-8-lifting-v1.json) [arithmetic](../certificates/milestone-8-8-arithmetic-v1.json) | Variable names must be fresh. |
| POINT | A | DECIDE LABEL FINITE | For algebraic triples the direct graph determines the exact minimum and every winning tuple in finitely many operations. | [master](../results/milestone-8-10-master-theorem.md) | [lifting](../certificates/milestone-8-8-lifting-v1.json) | No end-to-end runtime guarantee. |
| RAY | A | DECIDE EVENTS FINITE | For algebraic S,I a finite ordered refinement determines all positive penalty sections and open intervals with events. | [master](../results/milestone-8-10-master-theorem.md) | [rays](../certificates/milestone-8-8-rays-v1.json) | A sample alone cannot describe a varying branch. |
| PATTERN | A | BOUND EVENTS LABEL CELLS | Over arbitrary admissible reals the winner graph and complete label patterns with repetitions, ties and relative boundaries are semialgebraic. | [master](../results/milestone-8-10-master-theorem.md) | [pred](../certificates/milestone-8-6-predicates-v1.json) [projection](../certificates/milestone-8-8-projection-v1.json) | No claim of a minimal partition. |
| TASK2 | A | POINT COUNT BOUND SIGN BIAS EQUAL PATTERN | Recover every physical winner, its geometry, multiplicity and loss for the stated domain. | [master](../results/milestone-8-10-master-theorem.md) | [assembly](../certificates/milestone-8-10-assembly-v1.json) | Algebraic execution and arbitrary-real specification differ. |
| TASK3 | A | EVENTS RAY COUNT STRICTCUT PARTICIPATE PATTERN | The graph specifies disappearance, coexistence and internal phase sets. The axis-only case can begin at zero. | [master](../results/milestone-8-10-master-theorem.md) | [assembly](../certificates/milestone-8-10-assembly-v1.json) | The narrower equal-and-opposite question uses the separate graph test. |

## Case

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| SEPARATE | C | TASK1 CUT EQUAL SIGN | The rational 3/5,9/10,1/40 witness in the scope forces opposite-sign storage while excluding equal magnitudes. | [cut](../results/milestone-8-6-disappearance-audit.md) [audit](../results/adversarial-audit-7b2301d.md) | [boundary](../certificates/milestone-8-6-boundary-v1.json) [polygon](../experiments/audit_polygon_loss.py) | The trial need not win. |
| CASES | E | LABEL CUT COUNT | The five fixed cases in 8.9 §2 have physical counts 4,4,2,2,6 in that order. | [caseproof](../results/milestone-8-9-case-reconciliation.md) | [cases](../certificates/milestone-8-9-fixed-v1.json) [global](../certificates/global-suite-replay.json) | Global exclusions partly inherited. |
| HALF | C | CASES | At 1/2,1,1/100 the unique root in (0.18,0.19) of the master §7 polynomial yields the sole sign orbit. | [master](../results/milestone-8-10-master-theorem.md) [halfproof](../results/milestone-1-independent-proof.md) | [polygon](../experiments/audit_polygon_loss.py) [halfcert](../certificates/target-milestone1-replay.json) | Global uniqueness requires the exclusion proof. |
| TEN | E | COUNT ORDER | At equal importance the six regimes in 8.9 §2 include ten physical configurations at the triple point. | [six](../results/milestone-4-complete.md) [triple](../results/milestone-4-sparse-exchange.md) | [reconcile](../certificates/milestone-8-9-reconciliation-v1.json) | Global locations and uniqueness inherited. |
| LITERAL | E | TEN EQUAL SIGN | The narrower symmetric penalty ranges are the four cases in the scope record. For unequal importance the set is empty. | [six](../results/milestone-4-complete.md) [audit](../results/adversarial-audit-7b2301d.md) | [reconcile](../certificates/milestone-8-9-reconciliation-v1.json) | Conditional on the six-row theorem for I=1. |
| ANCHOR | E | LIMIT COUNT SEPARATE | At S=3/5,I=9/10 the counts are 2,4,2 below, at and above C. The dual rescales C by 10/9. | [caseproof](../results/milestone-8-9-case-reconciliation.md) [anchorproof](../results/milestone-6-unequal-three-fifths-ray.md) | [anchor](../certificates/unequal-three-fifths-ray-replay.json) [raycases](../certificates/milestone-8-9-rays-v1.json) | The 27-panel exclusion is inherited. |
| LOW | E | EVENTS LIMIT COUNT | At 3/10,99999/100000 the seven counts are 2,4,2,2,2,2,2 with exchange before activation and continuous disappearance. | [caseproof](../results/milestone-8-9-case-reconciliation.md) | [low](../certificates/unequal-low-complete-ray-v6.json) [raycases](../certificates/milestone-8-9-rays-v1.json) | Local and event checks do not replace the inherited 56-panel proof. |
| DRIVER | E | SMALL RAY | At 3/5,1/50 only two first-axis configurations win, with cost 7/3750 and C=0. | [caseproof](../results/milestone-8-9-case-reconciliation.md) | [axis](../certificates/completeness-assembled-ray-v1.json) [raycases](../certificates/milestone-8-9-rays-v1.json) | This exercises an axis shortcut. |
| SPARSE | E | ORDER COUNT | At q=j=2⁻⁶⁰ and λ=q²/10 one off-axis orbit wins, with reciprocal transport. | [caseproof](../results/milestone-8-9-case-reconciliation.md) | [sparse](../certificates/participating-sparse-output-v1.json) [raycases](../certificates/milestone-8-9-rays-v1.json) | No extrapolation from the point to other sparse regimes. |
| SEAM | C | ORDER FINITE | At the algebraic tuple defined in the seam proof with S=4/5 a single sign orbit wins with physical Hessian nullity one. | [seamproof](../results/singular-interface-winner.md) | [seam](../certificates/milestone-8-7-seam-v1.json) | Local cubic bounds and global exclusion are both needed. |
| RESTRICT | C | CUT TRIAL | At S=1/2 the five positive restricted endpoints in 8.9 §4 lie strictly below the corresponding global cutoffs. | [caseproof](../results/milestone-8-9-case-reconciliation.md) | [raycases](../certificates/milestone-8-9-rays-v1.json) [polygon](../experiments/audit_polygon_loss.py) | No such inference at the zero restricted endpoint. |

## Optional

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| VALUES | A | CHART CELLS | At fixed parameters stationary values form a finite set by smooth cell decomposition. | [decision](../results/milestone-8-8-exact-decision-audit.md) | [projection](../certificates/milestone-8-8-projection-v1.json) | Losing fibers may have positive dimension. |
| INVERSE | C | ORDER SLOPE CHART | The ordered inverse equations and guards retain all off-axis winners. | [selection](../results/milestone-8-5-selection-audit.md) | [inverse](../certificates/milestone-8-5-inverse-v1.json) [filters](../certificates/milestone-8-5-filters-v1.json) | The fixed asymmetric filter test alone is insufficient. |
| FAST | A | INVERSE VALUES DECIDE RECOVER SMALL TAIL | Strict critical-value descent terminates given terminating exact decisions. Equality requires all charts. | [selection](../results/milestone-8-5-selection-audit.md) | [select](../certificates/milestone-8-5-selection-v1.json) | Implementation equivalence is outside this result. |

## Historical

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| STRICT | E | ORDER SLOPE | Strict unequal common and mixed interiors have the stated positive Hessian result in the historical register. | [regular](../results/intermediate-singularity-bands.md) | [m7](../certificates/milestone-7-export-audit-v1.json) | Reaudit if promoted. |
| AFFINE | E | ORDER SLOPE | No affine-weak singular winner is reported in the earlier exclusion proof. | [affine](../results/affine-singularity-exclusion-complete.md) | [m7](../certificates/milestone-7-export-audit-v1.json) | Keep outside main proof. |
| SYMMETRIC | E | ORDER EQUAL | The earlier exclusion covers equal-magnitude singular winners. | [sym](../results/symmetric-singularity-exclusion.md) | [m7](../certificates/milestone-7-export-audit-v1.json) | Keep outside main proof. |
| MERGERS | E | AXIS | Four earlier stationary merger examples lose to axes. | [mergers](../results/stationary-branch-mergers.md) | [m7](../certificates/milestone-7-export-audit-v1.json) | Examples only. |

## Record

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| REPLAY | E | - | 109 historical jobs have receipts, nine were freshly rerun. All 25 M8 jobs were rerun. | [audit](../results/adversarial-audit-7b2301d.md) | [m7](../certificates/milestone-7-export-audit-v1.json) [review](../certificates/adversarial-audit-7b2301d.json) | 100 historical jobs inherited. |
| SPOT | E | MOMENT | The objective comparison includes 142 rational tests. | [model](../results/milestone-8-1-reconciliation.md) | [spot](../experiments/check_m8_1_objective.py) | Finite controls do not prove global coverage. |
| LEAN | E | - | Partial Lean verification through 9.17 and a partial 9.18 case development. | [lean](../formal/milestone-9-18-cases.md) | [baseline](../certificates/milestone-9-1-lean-v2.json) [engine](../certificates/milestone-9-17-engine-v2.json) | Full MasterStatement remains unverified. |

## Excluded

| ID | Status | Parents | Statement | Proof | Check | Risk or limit |
|---|---|---|---|---|---|---|
| COERCIVE | D | - | Global coercivity fails along zero weights with both biases tending to minus infinity. | [master](../results/milestone-8-10-master-theorem.md) | [coverage](../certificates/milestone-8-4-coverage-v1.json) | Use EXIST. |
| FREEBIAS | D | - | A freely variable dropped bias at an optimal axis contradicts μ>0. | [model](../results/milestone-8-1-reconciliation.md) | [coverage](../certificates/milestone-8-4-coverage-v1.json) | Use AXIS. |
| PRINTED | D | - | The printed T38 item 2 equality omits q. | [correct](../results/milestone-8-2-lemmas.md) | [ident](../experiments/check_m8_2_identities.py) | Use BARRIER. |
| ALLREGULAR | D | - | Universal nonsingularity fails at the singular interface. | [seamproof](../results/singular-interface-winner.md) | [seam](../certificates/milestone-8-7-seam-v1.json) | Use ISOLATE. |
| BENCH | U | - | Agreement and cost for the unrestricted general-selector anchor run remain unverified. | [prior](../results/milestone-7-completion.md) | [m7](../certificates/milestone-7-export-audit-v1.json) | No benchmark claim. |
| CENSUS | U | - | A minimal atlas or exhaustive geometric catalogue of singular seams remains unverified. | [prior](../results/milestone-7-completion.md) | [m7](../certificates/milestone-7-export-audit-v1.json) | Use PATTERN. |
