# Milestone 9.12 — Global value selection and physical recovery

**Verified in Lean for all admissible real parameters.** The 72 systems
select a unique value. Every signed point at that value contributes one
off-axis orbit, even on a shared chamber boundary. Every eligible axis
orbit is included at equality. Each orbit contributes exactly two
physical configurations. The formula for the finite total assumes
finiteness of the off-axis winning set.

This is section 3 of the [master theorem](../results/milestone-8-10-master-theorem.md)
and section 1 of the [selection audit](../results/milestone-8-5-selection-audit.md).
The [plan](milestone-9-1-baseline.md) separates this argument from the
complex isolation proof and the faster inverse algorithm.

## Statement comparison

In [Model.lean](MaisO51/Model.lean), `Admissible p` requires
$0<S<1$, $I>0$ and $\lambda>0$. Each configuration has four unrestricted
real coordinates $(w_1,w_2,b_1,b_2)$. The objective is the expectation
under the independent mixed inputs, with the second error weighted by
$I$ and penalty $2\lambda w_1^2w_2^2$. Write $\mu=(1-S)/2$,
$v=(1-S)/3-\mu^2$ and $A=\min(1,I)v$. A winner compares against every
configuration, including both axes and the origin.

The following rows compare the source predicate with
[Selection.lean](MaisO51/Selection.lean) in quantifier order.

| Source | Lean statement and check |
| --- | --- |
| $\mathcal C_p(x,u)$ | `RootAt` requires a listed system and a compatible solution at value $u$ mapping to $x=(\sigma,a,t,b_1,b_2)$. The index is existential. `covered_root` regroups the witnesses of [Covered](MaisO51/Systems.lean). `root_iff_candidate` uses both directions of `covered_iff`. |
| $u\le A$ | The first conjunct of `SystemSelected` admits equality. [Attainment](MaisO51/Attainment.lean) supplies an axis configuration realizing $A$ for every input. |
| $u=A$ or $\exists x\,\mathcal C_p(x,u)$ | The second conjunct supplies an attained value in either branch. It also allows both branches at once. |
| $\neg\exists y,h\,(\mathcal C_p(y,h)\land h<u)$ | The challenger uses a fresh point and value. `system_selected_iff` identifies this test with the universal lower bound on all physical candidates in [Selected](MaisO51/Targets.lean). Ties survive. |
| The selected value equals the minimum | `selected_minimum` compares a witness with an actual global winner. On axis the axis lower bound applies. Off axis `winner_candidate` supplies the four stationarity conditions. Conversely any minimum satisfies the three tests. `system_minimum` and `system_selected_unique` prove equivalence and unique existence. |
| Keep every winner | `recover_winner` and `recover_systems` quantify over every physical tuple in both directions. `selected_off_axis` recovers the inverse coordinates. `selected_axis` uses the exact equality cases of the axis bound. |
| Ties at the benchmark | `coexistence_iff` requires $u=A$ and a nonempty winning root set. `superposition_iff` gives precisely $u<A$. No dimension bound on losing or winning stationary sets enters the proof. |

## Orbit keys and physical signs

[OrbitRecovery.lean](MaisO51/OrbitRecovery.lean) uses the inverse identities
in [Reduction.lean](MaisO51/Reduction.lean). For $a,t>0$ the base point is
$(\sqrt a,\sigma t/\sqrt a,b_1,b_2)$. Its first weight is positive.
Both choices of simultaneous sign recover the same $w_1^2$, $|w_1w_2|$,
product sign and biases. `unique_lift` identifies any two winning
descriptions of that tuple. `rootRepEquiv` constructs the two-sided
equivalence with [positive-first-weight representatives](MaisO51/Phases.lean).
`nonaxis_tie_iff` therefore compares distinct points after taking the union.

`selected_axis_label` requires $u=A$. The label `false` is available for
$I\le1$ and gives $(1,0,0,\mu)$. The label `true` is available for
$I\ge1$ and gives $(0,1,\mu,0)$. These branches use no division.
The active unit weight excludes the all-zero pair. At $I=1$ both
labels are available if the benchmark wins. `swap_winner_distinct`
shows that exchanging unequal magnitudes at $I=1$ gives a different
winning orbit.

Each base point has a positive first nonzero weight. Thus no base
point can be a reversal of another one. `signed_same_iff` proves
that two lifts belong to the same orbit exactly when their keys agree.
`orbit_tie_iff` covers ties across all keys, including the two axes.
`systemWinnerEquiv` gives a bijection from a Boolean sign paired with
either a winning root or an eligible axis label onto the physical
winners. `system_lift_root` and `system_lift_axis` check each forward
map by definitional equality. The sign flips both weights and leaves
the biases unchanged.

`winner_structure` adds the negative product, positive biases and the
necessary condition $I=1$ at equal magnitudes from
[9.10](milestone-9-10-sign.md) and [9.11](milestone-9-11-charts.md).
These facts strengthen the conclusion after selection.

## Counts and remaining targets

In [WinnerCount.lean](MaisO51/WinnerCount.lean), `root_finite_iff` and
`winner_finite_iff` transfer finiteness in both directions. For a finite
set of $n$ winning roots, `axis_label_count` and `system_count` give

$$
\#\mathrm{winners}=2\left(n+\mathbf 1_{u=A}(1+\mathbf 1_{I=1})\right).
$$

For example, if $u=A$, $I=1$ and $n=1$, there are four axis tuples and
two off-axis tuples. This is a conditional count. It asserts no such
parameter example. The proof of the sum of cardinalities explicitly
uses finiteness since `Set.ncard` alone cannot certify it.

`selection_and_recovery` proves the entire second conjunct of
[CandidateTarget](MaisO51/Targets.lean). `candidate_target_iff` isolates
the remaining eight-variable formula requirement. `winner_target_iff`
proves that `WinnerTarget` is equivalent to that requirement together
with finiteness and the 640 bound on off-axis representatives for
every admissible input. Given those facts the physical count is at most
$2(640+2)=1284$. Finiteness, the 640 bound, formula construction and
the faster inverse implementation remain unverified here.

## Reproduction and audit

Run from the problem directory in PowerShell with the pinned Lean
and Mathlib environment.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_12_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_12_selection.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Selection audit failed" }
```

The [driver](../experiments/run_m9_12_lean.py) builds the 21 prerequisites
and three new modules with Lean 4.19.0 and warnings as errors. It logs
each Lean process, stdout, stderr, elapsed time, CPU, current and peak
memory and exit code. The [checker](../experiments/check_m9_12_selection.py)
replays the [9.11 receipt](../certificates/milestone-9-11-charts-v1.json)
and checks the [9.12 receipt](../certificates/milestone-9-12-selection-v1.json).
The 62 new declarations include 49 theorems. Their axiom reports use
only `propext`, `Classical.choice` and `Quot.sound`.

The 50 negative controls delete 33 clauses, alter 11 conditions,
introduce one proof placeholder, forge two axiom reports and remove the
first line of each of three transcripts. The textual checks guard
against regressions. The Lean proofs and the statement comparison
above establish the mathematical result.

A separate exact test enumerates 384 synthetic relations using three
importance orders, four possible assignments to each of three points
(absent, below, at or above the benchmark) and a duplicated-code switch.
It compares direct minimization of the expanded physical list with
selection followed by lifting. The 114 coexistence cases, 102 off-axis
ties and 102 cases with a repeated winning description can overlap.
These are tests of the logic on mock inputs. They make no claim that
those assignments arise from the physical equations. No random seed
or floating-point tolerance is used.
