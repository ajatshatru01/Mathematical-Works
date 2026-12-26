# MAIS-O51 · Lean specification and module architecture

**Milestone 9.2 · 2026-12-24.** The [question](../PROBLEM.md) is represented
by the proposition **MaisO51.MasterStatement** in [Targets](MaisO51/Targets.lean).
That proposition remains **unverified**. The declarations in
[Checks](MaisO51/Checks.lean) are **verified** specification tests. They
do not assume the target. The [build receipt](../certificates/milestone-9-2-spec-v1.json)
records the precise boundary between definitions and proofs.

## 1. Build layout

The [9.1 baseline](milestone-9-1-baseline.md) remains byte-for-byte
unchanged. The [build driver](../experiments/run_m9_2_lean.py) invokes
the shared Lake environment and adds a fresh directory of compiled problem
modules to its search path. The problem files stay outside the default shared
library. A successful default library build alone cannot check these files.

| Import order | Responsibility |
|---|---|
| [MaisO51](MaisO51.lean) | Existing algebra and the real functions qVal, muVal and vVal |
| [Model](MaisO51/Model.lean) | Independent inputs, physical coordinates, objective, optimality and cut |
| [Phases](MaisO51/Phases.lean) | Canonical representatives, labels, multiplicities, incidence and events |
| [Exact](MaisO51/Exact.lean) | Finite number encodings, formula language and effective solver contracts |
| [Targets](MaisO51/Targets.lean) | Precise outstanding propositions and their conjunction |
| [Checks](MaisO51/Checks.lean) | Regression theorems proved from definitions |
| Audit92 | Generated inspection commands for every new named top-level declaration |

Each module imports its predecessor. New proofs can import just the
definitions they need. For example the probability proofs can import
Model, and integration can later import them alongside Targets.
The build checks the shared toolchain, Lake configuration and manifest
against the [9.1 receipt](../certificates/milestone-9-1-lean-v2.json),
the actual compiler version and the Mathlib checkout revision. The pins
are Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
Replaying uses the available prebuilt Mathlib dependencies. The fresh
build requirement applies to all local problem modules.

## 2. Fidelity to the source

The [8.10 master theorem](../results/milestone-8-10-master-theorem.md)
specifies the adopted algebraic-implicit answer. The following comparisons
are a human-readable audit of the definitions. Every entry describing
a target remains **unverified as a theorem** unless included in §4.

| Source | Lean representation | Scope and checks required |
|---|---|---|
| $0<S<1$, $I,\lambda>0$ | Parameters, RayDomain, Admissible | All coordinates are real. The ray domain leaves the penalty free. Admissibility strictly excludes zero. |
| Minimize over $\mathbb R^4$ | Config, coords, Winner | Fields are $w_1,w_2,b_1,b_2$ in that order. Winner compares to every configuration with a weak inequality. No sign, chamber, norm or stationary constraint is imposed. |
| $S\delta_0+(1-S)U[0,1]$ | inputLaw | The mass at zero and restricted real volume on the closed unit interval use nonnegative extended-real scalars. The interval has length one. Conversion by ofReal requires the domain bounds to recover the stated coefficients. |
| Independent $X,Y$ | jointLaw | Product measure on ordered pairs. This chooses the canonical joint distribution directly. Transfer from arbitrary independent random variables with these marginals belongs to 9.3. |
| First error | firstError | Target is the first coordinate. The preactivation uses $w_1^2 X+w_1w_2Y+b_1$. ReLU is maximum with zero. |
| Second error | secondError | Target is the second coordinate. The preactivation uses $w_1w_2X+w_2^2Y+b_2$. No feature swap is assumed. |
| Expectation and penalty | reconstruction, penalty, loss | One integral of the two squared residuals with importance on the full second residual. The added term is $2\lambda w_1^2 w_2^2$. No bias regularization. |
| Law and moments | ProbabilityTarget | Requires both probability measures, integrability of first and second moments, each squared error and their weighted sum, and all three moment identities. Mathlib's total integral alone would give no integrability guarantee. |
| Two transformations | SameOrbit, flipWeights, exchangeFeatures, dual, SymmetryTarget | Only both weights are reversed, with both biases fixed. Feature exchange swaps the biases too, sends $(I,\lambda)$ to $(1/I,\lambda/I)$ and scales the value by $I$. |
| I · Attainment | AttainmentTarget | Requires actual attainment, compactness in the four-coordinate topology through $A=\min(1,I)v$, the axis lower bound and exactly the eligible optimal axis families. At equal importance both are included. The dropped bias must be $\mu$, as corrected in 8.1. Global coercivity is absent. |
| II · Selection | Candidate, Selected, CandidateTarget | Four physical derivatives vanish off the axes. The value must be attained by a candidate or axis, no higher than $A$ and no higher than any candidate. Two equivalences require all selected values and the full winning fiber, including ties. The polynomial graph includes the actual loss coordinate. |
| II · Structure | Representative, AxisCount, WinnerTarget | Off-axis first weight is positive for one representative. The target requires its uniqueness per sign orbit, negative interference, both positive biases and $I=1$ for equal magnitudes. It separately requires finiteness, at most 640 representatives and $\#W=2(n+a)\le1284$. The axis contribution $a$ is 0, 1 or 2. An infinite set cannot pass by having ncard zero. |
| III · Definition | Superposition, Improves, Cut | No winning axis is the definition of superposition. Strict improvement uses any feasible competitor. The cut is nonnegative and characterizes improvement at every positive penalty. Its existence and equivalence with superposition are goals. |
| III · Endpoints | AtCut, CutSpec, DisappearanceTarget | The cut is unique for each admissible pair, strictly below $A$, and rescales by swap. A positive cut admits all axis winners and every attained quotient tie. Above it precisely the eligible axes win. At zero there is no positive boundary section. |
| III · Limits | AtCut, configDistSq | An off-axis co-winner gives a lower bound for earlier winning interference. Without one, every sufficiently near subthreshold winner lies close to some optimal axis. In normalized order the cut then satisfies $C\le(I-q)v/2$. |
| III · Participation | quotientSet, participationSet, ParticipationTarget | Supremum and infimum have explicit nonemptiness and boundedness obligations. The quotient uses the same loss at zero penalty only to remove the penalty term. No minimization at zero is assumed. Participation uses strict comparison with the infimum, the positive lower bound and the unit-importance trial. |
| IV · Patterns | Label, Phase, HasPhase | Both signed corner vectors, magnitude order and interference sign are recorded. Zero has its own sign code and is active for canonical chamber reporting. Lists enumerate distinct representatives exhaustively while allowing repeated labels. Each axis has its own presence bit. |
| IV · Boundaries | Approaches, RelativeBoundary, Incident | Both sides have admissible witnesses at every positive radius. Relative boundaries restrict the center too. Physical incidence uses reconstructed quadruples, so zero weights require no division. An ambient limit may have zero penalty. |
| IV · Events | SideLimit, Occurs | The nearby penalty and winner are chosen inside each radius quantifier. Activation needs one limiting winner, the same corner and opposite active statuses. Exchange requires two distinct winners with exclusive opposite limits. Ties, non-axis ties, coexistence, interfaces, activation, exchange and disappearance have separate flags. |
| IV · Classification | GraphDescription, DiagramTarget | Quantifier-free polynomial descriptions for minimum, all winners, threshold, phases, events, boundaries and phase incidence. Phase existence and length, algebraic encoding adequacy and both computable procedures are additional obligations. |

The physical candidate condition avoids choosing an inverse chart in
advance. The 9.7–9.8 proof must relate partial derivatives in physical
coordinates to the open off-axis coordinates and the 72 closed systems,
including shared boundaries. This equivalence, the reduction to six
ordered charts and the numerical witnesses are separate proof obligations
in the [gap register](milestone-9-1-baseline.md). The statement requires a
correct classification independently of which solver implementation
realizes it.

## 3. Exact outputs and quantifiers

**All real parameters.** A Term is a finite polynomial syntax with
integer coefficients and variables indexed by Fin. Formula uses weak
comparison, negation and conjunction, which also express equality,
strict comparison and finite disjunction. HasFormula requires a single
such syntax tree to work on the entire input space of the relation.
There are no arbitrary real constants or predicate oracles. In the graphs
the first coordinates are $S,I,\lambda$ or $S,I,C$ as appropriate.
A winning tuple is always in physical order. The value graph adds $m$.
The candidate graph uses $S,I,\lambda,w_1,w_2,b_1,b_2,u$.

**Exact finite input.** A signed integer is a pair of naturals interpreted
as their difference. A rational denominator is a natural plus one.
AlgCode gives integer coefficients in ascending order and an open
rational interval. Represents requires a root inside and uniqueness
there. Multiple roots are allowed. CodeAdequacy requires equivalence
with being algebraic over the rationals. Different certificates can
represent the same number. Both solver targets quantify over every
valid representation. Computable is Mathlib's total computability
predicate on finite data. Invalid codes impose no correctness condition
on the returned data. Totality on these codes is an explicit engineering
choice. A future solver can reject them with a default finite output.

**Point output.** PointProcedure requires one computable function for
all encoded triples. PointCorrect requires codes for the minimum and
threshold, a duplicate-free exhaustive list of physical tuples and their
labels, and all seven flags in the order in events. Thus list length
counts physical configurations. The corresponding formula for orbit
counts is separately required by WinnerTarget.

**Ray output.** RayProcedure requires one computable function of the
two input codes. Its ordered positive cuts carry exact point outputs.
Each open complementary interval has one ordered algebraic sample,
constant event flags and a list of continuous winning branches. A
branch stores its finite label and the prefix code of a formula in
$(\lambda,m,w_1,w_2,b_1,b_2)$. Tokens 0 and 1 introduce a variable
or integer, 2 and 3 arithmetic, 4 comparison, 5 negation and 6
conjunction. The decoding convention and effective root operations
must be justified in 9.17. A sample cannot stand in for a branch.
At every penalty on the interval the branch list is exhaustive and
duplicate-free. The same definition permits no cuts and one unbounded
sector. A positive disappearance threshold must appear among the cuts.

The local increase of synthInstance.maxSize in the two procedure
definitions accommodates the nested finite product and list encodings
when elaborating Primcodable instances. It adds no axiom and supplies
neither a solver nor a proof of its correctness.

## 4. What has been proved

The [15 regression theorems](MaisO51/Checks.lean) check the original
objective by definitional equality, strict parameter exclusions,
admissibility of a test triple and a configuration with a negative bias,
the sign involution and equivalence relation, separation of feature
exchange, retention of biases, equal-importance axis membership, the
zero-corner rule, the zero-cut equivalence, conditional uniqueness of
a cut, uniqueness of a represented number, rejection of an ambiguous
zero polynomial and exclusion of zero from ray sectors. In particular
cut_unique assumes two witnesses of Cut and proves their equality.
It establishes no existence result. The axis membership test checks the
specified family without claiming the members globally minimize.

All new named declarations have explicit axiom inspections. The only
allowed dependencies are propext for extensionality of propositions,
Quot.sound for quotients and Classical.choice for nonconstructive
selection in imported mathematics. Axiom inspection of a proposition
definition is distinct from inspecting a proof of it. In particular
these inspections establish no constructive realization of the solver.

## 5. Reproduction and next obligation

Run from the problem directory in PowerShell with the shared pinned
environment and Python 3.13.4. The [receipt checker](../experiments/check_m9_2_spec.py)
requires a fresh local build. It rejects omitted clauses and damaged
axiom reports. Source checks supplement the correspondence review and
cannot establish semantic equivalence by themselves.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_2_lean.py
if ($LASTEXITCODE -ne 0) { throw $run }
& $py -B -X utf8 experiments/check_m9_2_spec.py --run-dir $run[0]
if ($LASTEXITCODE -ne 0) { throw "Specification audit failed" }
~~~

The driver uses one log directory per run and records each actual Lean
process, elapsed and CPU time, current and peak memory, compilation
order, compiler output and exit status. The next proof target is
ProbabilityTarget in 9.3, beginning with normalization of inputLaw.
The original algebraic file and 9.1 evidence are preserved.
