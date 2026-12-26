# Milestone 9.7 | Prediction moments and closed scalar chambers

**Verified in Lean.** [Moments.lean](MaisO51/Moments.lean) and
[Chambers.lean](MaisO51/Chambers.lean) establish the scalar identities in
[§2 of the master theorem](../results/milestone-8-10-master-theorem.md)
and [B3](../results/directive-foundations-2026-11-28.md). Every compatible
extension gives the actual scalar loss and its full first derivative,
including at simultaneous zero corners. The 72 joint stationarity
systems and their coverage remain **unverified in Lean** at this stage.

## Variables and expectation

Assume $0<S<1$, write $q=1-S$, and use the independent mixed inputs
of [Probability.lean](MaisO51/Probability.lean). Write $a$ for the
source's scalar signal $\alpha$, $z$ for the signed cross coefficient,
and $b$ for an arbitrary real bias. The off-axis domain is $a>0$,
$z\ne0$. The three coordinates of `ScalarPoint` are $(a,z,b)$ in
that order. The signal is an independent variable during differentiation.

Let $u=b+aX+zY$ and $T_n(s)=(s_+)^n$.

| Source quantity | Lean interpretation |
|---|---|
| $T_n$ | `truncPow` uses the [model](MaisO51/Model.lean) ReLU. `trunc_deriv` proves $T_n'=nT_{n-1}$ for every integer $n\ge2$, including at zero. `trunc_C1` proves continuous differentiability. |
| $M=\mathbb E[T_2(u)]$ | `predictionMoment` is a joint integral. `prediction_formula` evaluates it for every nonzero $a,z$. |
| $\mathbb E[Xu_+]$ | `crossMoment` integrates the first input times the prediction. `prediction_deriv` proves $\partial_a M=2\mathbb E[Xu_+]$ for all real $a,z,b$. |
| $F_S(a,z,b)$ | `scalar_moments` expands the original [scalar loss](MaisO51/Reduction.lean), uses $\mathbb E[X^2]=q/3$ and gives $F_S=q/3+M-2\mathbb E[Xu_+]$. |

## Derivation and assumption checks

`trunc_integral` applies the fundamental theorem of calculus to the
primitive $T_{n+1}(b+zx)/((n+1)z)$ for $n\ge1$. This works for either
sign of nonzero $z$. `trunc_square` integrates twice. The four terms
of `momentFormula truncatedTable` are therefore

$$
\begin{aligned}
M={}&S^2 T_2(b)\\
 &+\frac{Sq}{3a}[T_3(b+a)-T_3(b)]\\
 &+\frac{Sq}{3z}[T_3(b+z)-T_3(b)]\\
 &+\frac{q^2}{12az}[T_4(b+a+z)-T_4(b+a)-T_4(b+z)+T_4(b)] .
\end{aligned}
$$

The atom, the two edges and the square enter with their respective
mixture weights. Lean factors the denominators so the $a$ dependence
is explicit. For $|t-a|<1$, the absolute derivative of the integrand
at $t$ is bounded by $2|X|(|b+aX+zY|+|X|)$. This function is continuous
and integrable on the compact input support. `prediction_deriv` uses
this bound to justify differentiating under the expectation.

`PowerRule` records the derivative identity needed for both truncated
and selected powers. `momentFormula_deriv` differentiates only in $a$,
keeping $S,z,b$ fixed. The atom and the edge involving only $z$ are
constant in this derivative. `cross_formula` identifies `momentSlope`
with twice the cross moment using equality on a neighborhood where
$a\ne0$. Thus `scalar_formula` proves the rational expression
`lossFormula truncatedTable` equals the expectation for $a,z\ne0$.
Only after this step may the second signal be set to $t^2/a$.

At $z=0$ [`scalar_uncoupled`](MaisO51/Scalar.lean) reduces to the
conditional loss. At $a=0$, `scalar_signal_zero` gives
$v+\mathbb E[((b+zY)_+-\mu)^2]$. Neither identity evaluates the
rational expression at a zero denominator.

## The 12 signed extensions

`CornerCode` orders the corners as $(b,b+a,b+z,b+a+z)$.
`closedSide` assigns a weak nonnegative inequality to a plus and a weak
nonpositive inequality to a minus. `branchPower` retains $s^n$ for a
plus and returns zero for a minus. These are the rows of `signedCodes`.

| Coefficient | Codes |
|---|---|
| $z>0$ | `----` `---+` `--++` `-+-+` `-+++` `++++` |
| $z<0$ | `----` `-+--` `-+-+` `++--` `++-+` `++++` |

* `twelve_codes` proves six distinct entries per sign. `chamber_cover`
  constructs a code for every point in the domain. `chamber_listed`
  proves the converse restriction for **every** compatible assignment
  by the strict corner order, including arbitrary choices at zeros.
  `chamber_closed` proves closedness of the four weak inequalities.
* `branch_rule` and `chamber_prediction` prove that the selected
  moment and its signal derivative give the same moment and twice the
  same cross expectation on the chamber.
* At a zero argument both branches of a power of degree at least two
  agree in value and slope. `match_power` composes this identity with
  the affine corner function. `formula_match` propagates it through
  the moment and its signal derivative. The lowest power in the loss
  remains quadratic. Division occurs only at nonzero denominators.
* `closed_extensions` proves $C^1$ regularity of the scalar loss and
  `FirstOrderMatch` for every compatible code. That predicate includes
  equality of values, $C^1$ regularity for each expression and a common
  Fréchet derivative on the full three-dimensional space.
  `seam_agreement` equates the values and derivatives of any two
  compatible formulas, without assuming movement tangent to a face.
  No second derivative of the loss is required.
* `positive_double_seam` covers $z=a,b=-a$. `negative_double_seam`
  covers $z=-a,b=0$. Both allow either assignment at each zero.
  `second_closed_iff` clears the second signal denominator in all four
  inequalities by multiplying by positive $a$, preserving equalities.

## Reproduction and audit

Run from the problem directory in the pinned shared Lake environment.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_7_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_7_moments.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Moment audit failed" }
```

The [driver](../experiments/run_m9_7_lean.py) uses Lean 4.19.0 with
warnings as errors. It rebuilds 11 local modules and records compiler
output, errors, exit status and independently sampled CPU, elapsed
time, current and peak memory. The [checker](../experiments/check_m9_7_moments.py)
replays [9.6](../certificates/milestone-9-6-attainment-v1.json) and
compares the [9.7 receipt](../certificates/milestone-9-7-moments-v1.json).
The 59 new named declarations include 37 theorems. The allowed
foundations are propositional extensionality (`propext`), quotient
soundness (`Quot.sound`) and classical choice (`Classical.choice`).

The 34 new negative controls cover 26 omitted clauses, a wrong square
coefficient, strict boundary tests, a corrupted code list, a proof
placeholder, two forbidden axiom reports and two incomplete transcripts.
For instance, at $a=z=1,b=-1$ strict inequalities would exclude both
zero corners from all chambers. The independent integer grid uses
doubled coordinates $2a,2|z|\in\{2,4,6\}$ and $2b=-14,\ldots,8$
for each sign. Its 414 points include 348 interiors, 60 single zeros
and 6 double zeros. The receipt records an interior witness for each
signed code. These tests supplement the universal Lean proofs.

Milestone 9.8 will apply the scalar extensions to the two-output
objective and establish the cleared stationarity systems. The full
winner, disappearance and phase-diagram targets remain open in Lean.
