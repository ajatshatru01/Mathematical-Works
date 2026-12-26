# Milestone 9.8 — Off-axis stationarity and the 72 systems

**Verified in Lean.** For every admissible parameter triple, every physical
configuration $z$ and every real value $u$, §2 of the
[master theorem](../results/milestone-8-10-master-theorem.md) gives the following equivalence.

$$
  \mathrm{Covered}(p,z,u)
  \iff \mathrm{Candidate}(p,z)\ \land\ \mathrm{loss}(p,z)=u .
$$

[Stationarity.lean](MaisO51/Stationarity.lean) connects the four derivatives in
[Targets.lean](MaisO51/Targets.lean) to the chart. [Systems.lean](MaisO51/Systems.lean)
proves the equivalence as `covered_iff`. In particular `winner_covered` includes
every off-axis winner and `root_realized` reconstructs a physical candidate
with the stated value from any retained root. A root need not be a minimum.
The separate winner selection and formula existence claims in `CandidateTarget`
remain unverified in Lean here.

## Statement comparison

| Source condition in §2 and the [coverage audit](../results/milestone-8-4-coverage-audit.md) | Lean encoding and check |
|---|---|
| $0<S<1$, $I>0$, $\lambda>0$ | `Admissible` from [Model.lean](MaisO51/Model.lean) is the sole parameter hypothesis of `covered_iff`. Both importance orders are allowed. |
| $w_1w_2\ne0$ | `Candidate` requires `¬ Axis z` and four actual `HasDerivAt` proofs in physical order $w_1,w_2,b_1,b_2$. `four_zero_iff` uses differentiability and the four basis vectors. A default derivative at a nonsmooth point would not suffice. |
| $s=\pm1$, $a,t>0$, biases unrestricted | `JointDomain` and `sheetPoint` use the tuple type `Physical` in chart order $(a,t,b_1,b_2)$. `chartCoords` from [Reduction.lean](MaisO51/Reduction.lean) takes $a=w_1^2$, $t=\lvert w_1w_2\rvert$ with the product sign. |
| $\Phi=(\sqrt a,st/\sqrt a,b_1,b_2)$ and simultaneous weight reversal | `oriented_chart` supplies a differentiable local map for either representative. `inverse_loss` pulls the loss back using $(w_1^2,s w_1w_2,b_1,b_2)$ near nonzero $w_1$. `SameOrbit` leaves both biases fixed. |
| Signals $a,t^2/a$, common interference $st$, weights $1,I$, penalty $2\lambda t^2$ | `firstInput`, `secondInput` and `jointValue` use the scalar losses. `jointExtension` substitutes their closed branches. The signal derivative in [9.7](milestone-9-7-moments.md) precedes the substitution. |
| Weak corner signs in order $b,b+\alpha,b+st,b+\alpha+st$ | `Compatible` uses `closedChamber` twice. [Chambers.lean](MaisO51/Chambers.lean) proves `second_closed_iff`, which multiplies all four second inequalities by positive $a$. `joint_cover` chooses a compatible pair in the same sign row. |
| $2\cdot6^2=72$ | `systems` pairs each of the two six-code lists with itself and attaches a Boolean sign. `seventy_two` proves length and absence of duplicates. The count is of indices, with no assertion of 72 distinct solutions or nonempty interiors. |
| Agreement at zero corners | `joint_match` applies `chamber_match` separately to both outputs for **any** compatible pair. Composing the equal first derivatives with the two input maps preserves agreement. `joint_open` concerns $a,t>0$ only. No neighborhood of fixed corner signs is required. |
| Unconstrained stationarity | `candidate_chart` uses both chain rules. `off_axis_smooth` proves $C^1$ regularity of the physical expectation off the axes. `winner_candidate` applies Fermat's theorem to a local minimum in the full physical space. |

## Clearing and equality cases

For a single branch with signal $A/k$ and interference $r$, `clearedPiece`
scales the four arguments to $kb,kb+A,kb+kr,kb+A+kr$.
`branch_scale` holds on each fixed branch, including zero. For $k,A,r\ne0$,
`cleared_piece_eq` gives $P=12k^3 A^2 r F$ where $F$ denotes that scalar
extension. The sign of this intermediate multiplier can be negative.
With $r=st$, use $(k,A)=(1,a)$ and $(a,t^2)$ respectively. `numerator_eq`
then uses $s^2=1$ to prove

$$
 D=12a^3t^5,\qquad N=sat^4P_1+IsP_2+D(2\lambda t^2)=DH .
$$

This equality holds throughout the open chart for the chosen extension,
even beyond its closed chamber. Hence differentiating it is justified at a
seam. `Poly4` generates polynomials from constants, the four projections,
addition, subtraction and multiplication. `poly_direction` proves closure
of this class under directional differentiation by induction. For fixed
$p,s,u$ and codes, `polynomial_system` proves all five left sides belong
to this class.

| Equation in `Equations` | Identity used by `equations_iff` |
|---|---|
| $aN_a-3N=0$ | $aD H_a=0$ |
| $tN_t-5N=0$ | $tD H_t=0$ |
| $N_{b_1}=0$ | $D H_{b_1}=0$ |
| $N_{b_2}=0$ | $D H_{b_2}=0$ |
| $N-uD=0$ | $D(H-u)=0$ |

`clearing_positive` proves $D,aD,tD>0$. All cancellations are reversible.
`stationary_iff` applies to each compatible pair and either orientation.
`Covered` existentially quantifies the index and chart tuple while retaining
the physical configuration and its value. No cardinality assumption about
the critical locus is used. The axes are handled separately in
[Attainment.lean](MaisO51/Attainment.lean).

## Replay and adverse tests

Run from the problem directory using the shared pinned Lake project.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_8_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_8_stationarity.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Stationarity audit failed" }
```

The [driver](../experiments/run_m9_8_lean.py) rebuilds 13 local modules
with Lean 4.19.0 and warnings as errors. Each compiler has separate output,
error, status and resource logs. The [checker](../experiments/check_m9_8_stationarity.py)
replays the [9.7 receipt](../certificates/milestone-9-7-moments-v1.json) and
compares the [9.8 receipt](../certificates/milestone-9-8-stationarity-v1.json).
It checks 56 new named declarations including 34 theorems. Their axiom
reports use only `propext`, `Classical.choice` and `Quot.sound`.

The 32 new negative controls remove 24 source clauses, change the power
of $t$ in $D$, replace $5N$ by $6N$, reverse the sign assignment, introduce
a proof placeholder, forge two axiom reports and truncate two transcripts.
For an explicit false root take $S=1/2,I=1,\lambda=1/6,s=1,a=t=1$
with $b_1=b_2=-3$. Both outputs are inactive in a neighborhood. Thus
$H=(1+t^2)/3$ and $N=4a^3(t^5+t^7)$. At $u=2/3$, $N=8,N_a=24,N_t=48$.
The altered system passes all five equations. The correct second residual
is $48-5\cdot8=8$, so the point is excluded.

As an independent integer check, take both signs, $a,t\in\{1,2,3\}$
and $b_1,b_2\in\{-6,\ldots,4\}$. The checker enumerates every allowed
assignment at zero corners. The 2,178 tuples have 1,105, 807, 236, 24 and
6 cases with respectively zero through four zero corners. In each four-zero
case all 16 assignments occur in the signed list. This finite check supplements
the universal Lean proof. No numerical tolerance or random seed is used.
