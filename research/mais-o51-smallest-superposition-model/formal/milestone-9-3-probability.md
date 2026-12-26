# Milestone 9.3 | Probability and integration

**Verified scope.** [Probability.lean](MaisO51/Probability.lean) proves
`MaisO51.probability_target : MaisO51.ProbabilityTarget`. This discharges
the first conjunct of [MasterStatement](MaisO51/Targets.lean). The other
five conjuncts remain **unverified** in this milestone. The proof uses the
[original question](../PROBLEM.md), the unchanged [model](MaisO51/Model.lean)
and the [9.2 specification](milestone-9-2-specification.md).

## Correspondence with the original inputs and objective

Write $q=1-S$, $\mu=q/2$ and $v=q/3-\mu^2$ as in
[the algebraic baseline](MaisO51.lean). The following rows correspond to
the hypotheses and integrand of the quoted problem in PROBLEM.md.

| Source requirement | Lean statement and check |
|---|---|
| $0<S<1$ | `probability_target` introduces a real $S$ and both strict inequalities. No hypothesis on weights, biases, $I$ or $\lambda$ is needed for this target. |
| $S\delta_0+q\,\mathrm{Uniform}[0,1]$ | `inputLaw` uses nonnegative extended-real weights. `inputLaw_probability` uses both signs and the unit Lebesgue length of the interval. `inputLaw_atom` gives mass $\mathrm{ofReal}(S)$ at zero. `inputLaw_restrict` retains all the mass on the closed interval. |
| Two independent inputs of this same law | `jointLaw_probability` normalizes the product. `joint_marginals` identifies both projection laws. `joint_independent` proves independence of those projections. |
| Any realization of the inputs | `independent_jointLaw` pushes forward the pair of measurable random variables on any probability space. Independence and the two given marginal laws imply exactly the product used in the model. |
| First and second squared errors | `firstError_continuous` and `secondError_continuous` use the original coordinates, including the mixed product and the separate biases. Taking the maximum with zero is continuous even at a zero preactivation. Measurability follows from continuity. |
| Weighted reconstruction and penalty | `reconstruction_continuous` and `reconstruction_measurable` apply to every real $I$. `independent_loss` proves integrability after pullback and equality of the original expected reconstruction plus $2\lambda w_1^2 w_2^2$ with `loss p z`. The penalty stays outside the integral. |

## Correspondence with ProbabilityTarget

The target in Targets.lean is imported unchanged. These are its conjuncts
in order, after the three initial introductions.

| Clause | Proof |
|---|---|
| Marginal and joint probability | `inputLaw_probability` and `jointLaw_probability` |
| Integrability of $x$ and $x^2$ | `input_integrable` for the identity and its square on the compact support |
| Mean $\mu$ and second moment $q/3$ | `input_mean` and `input_second_moment` specialize `input_moment` at 1 and 2 |
| Centered second moment $v$ | `input_variance` integrates $x^2-2\mu x+\mu^2$ using explicit integrability of the summands, then uses the two raw moments and unit mass |
| Every configuration, both errors and every real $I$ | `joint_integrable` on the compact product applied separately to all three continuous functions |

The input integral for any integrable real $g$ is
$Sg(0)+q\int_0^1 g(t)\,dt$ by `input_integral`. The replacement of
$[0,1]$ by $(0,1]$ in `input_moment` applies only to Lebesgue measure.
For a positive natural exponent $n$, the atom contributes zero and the
answer is $q/(n+1)$. The extension to $n=0$ is **disproved** by
`input_zeroth_moment`. The integrand then equals one everywhere and
$1\ne q$. This also checks the normalization independently of the
positive-power calculation.

## Conditioning and the four pieces

For every continuous real $f$ on $\mathbb R^2$, `joint_condition_first`
integrates over the second coordinate with the first fixed.
`joint_condition_second` gives the other order. These are Fubini identities
for independent inputs. They require no choice of a conditional density
at the atom. Applying the marginal integral twice gives
`joint_decomposition`,

$$
\begin{aligned}
\mathbb E[f(X,Y)]={}&S^2 f(0,0)+Sq\int_0^1 f(0,y)\,dy\\
 &+Sq\int_0^1 f(x,0)\,dx+q^2\int_0^1\int_0^1 f(x,y)\,dy\,dx .
\end{aligned}
$$

The edges have different arguments even when their coefficients agree.
The proof uses integrability on the Lebesgue square before separating
the last two terms. In particular, any of the three continuous error
integrands above can be substituted directly. No symmetry of $f$ is assumed.

## Verification and reproduction

Run from the problem directory with the shared pinned Lake project and
the repository virtual environment.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_3_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean build failed in $run" }
& $py -B -X utf8 experiments/check_m9_3_probability.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Probability audit failed" }
```

The [driver](../experiments/run_m9_3_lean.py) builds the five local
dependencies and the probability module into a fresh directory with
warnings treated as errors. The pinned Lean version is 4.19.0. Each
compiler process has separate output and error logs, exit status and
independently sampled CPU, elapsed time, current and peak resident memory.

The [checker](../experiments/check_m9_3_probability.py) compares the
build with the [9.2 inputs](../certificates/milestone-9-2-spec-v1.json)
and [9.3 receipt](../certificates/milestone-9-3-probability-v1.json).
All 24 named theorems have `#print axioms` checks. Allowed foundations
are `propext`, `Classical.choice` and `Quot.sound`. The 20 negative
controls cover missing clauses, a false atom coefficient, a placeholder
proof, two forbidden axiom reports and a missing audit entry. These
text and transcript checks guard against regressions. Lean verifies the
encoded claims and the tables above document the semantic comparison.

The next obligation is 9.4, covering scalar loss, the two symmetries,
normalized penalty and value, and both directions of the off-axis
coordinate transformation.
