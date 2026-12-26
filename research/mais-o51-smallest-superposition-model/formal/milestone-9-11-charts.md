# Milestone 9.11 — Bias positivity and the six ordered charts

**Verified in Lean.** For every $0<S<1$, $I>0$, $\lambda>0$ and every
off-axis global minimizer of the physical loss, both biases are strictly
positive. Equal weight magnitudes imply equal biases and $I=1$.
Each such configuration has exactly one of six ordered chart labels.
The stronger signal is in the common chamber. The weaker signal is
mixed, common or affine.

This proves steps 2 and 3 of section 3.1 of the
[master theorem](../results/milestone-8-10-master-theorem.md) under the
[9.11 plan](milestone-9-1-baseline.md). It uses the negative product
proved in [9.10](milestone-9-10-sign.md). The uniqueness of a chart
label does not imply uniqueness or finiteness of its roots. The global
value selector, orbit recovery and cardinality conclusions of
[WinnerTarget](MaisO51/Targets.lean) remain separate obligations.

## 1. Stationarity in a single bias

Use $a>0$ for the signal, $t>0$ for the magnitude of the interference
and $b$ for the bias. Write $q=1-S$, $\mu=q/2$, $v=q/3-\mu^2$ and
$G(a,t,b)=F_S(a,-t,b)$. From [Scalar.lean](MaisO51/Scalar.lean),
$H(s)$ is the conditional error, $2R(s)=H'(s)$ and $s_*$ is its unique
optimal shift. The error is constant on $s\le-a$, strictly decreasing
from $-a$ to $s_*$ and strictly increasing thereafter.

[NoiseSlope.lean](MaisO51/NoiseSlope.lean) proves the
[scalar derivative claim](../results/scalar-reduction-theorems.md)
by differentiating the exact integral over a moving interval. For all
real $b$,

$$
G=S H(b)+\frac q t\int_{b-t}^b H(s)\,ds,\qquad
G_b=2S R(b)+\frac q t\{H(b)-H(b-t)\}.
$$

| Formal statement | Hypotheses and conclusion |
|---|---|
| `negative_bias_deriv`, `optimal_balance` | `BiasBalance` says exactly $G_b=0$. A global minimum over all real biases satisfies it by Fermat's theorem. |
| `live_of_budget` | If $b\le-a$, the whole interval and the atom are dead, giving $q/3>v$. Each winner row has $G\le v$ by the axis budget, hence $b>-a$. |
| `bias_window` | For every live stationary bias, $s_*<b<s_*+t$ and $H(b)<H(b-t)$. If $b\le s_*$ the derivative is negative. Once $b>s_*$ the positive atom term forces the strict endpoint gap, so $b-t<s_*$. |
| `interference_positive` | $G_t>0$ with $a,b$ held fixed. It is $q/t^2$ times $tH(b-t)-\int_{b-t}^b H(s)\,ds$. Unimodality bounds the integrand by the left endpoint, strictly at the right endpoint. Continuity makes the integral inequality strict, even when part of the interval is dead. |

[LiveBias.lean](MaisO51/LiveBias.lean) proves `balance_unique` for any
two live stationary biases. On the allowed window $R(b)$ is nondecreasing.
In the negative part this follows from the two positive increasing
factors in the middle formula for $R$. Above zero it is affine, and
both formulas agree at zero. Also $H(b)$ increases strictly while
$H(b-t)$ is nonincreasing. Hence the balance cannot vanish twice.
Only uniqueness among existing live solutions is needed here.

For $b\ge t$, `affine_balance` reduces stationarity to
$b=\mu(1-a+t)$. Conversely if this center is at least $t$, it is a
live stationary point, so uniqueness forces any live stationary bias
to be that center. This is `affine_iff`. Its cost (`affine_floor`)
is $v((1-a)^2+t^2)$, also at the boundary $b=t$.

## 2. Physical weight variations and strict positivity

[WeightSlope.lean](MaisO51/WeightSlope.lean) defines `signalSlope` and
`noiseSlope` as actual one-variable derivatives of the physical scalar
loss. The [closed-extension theorem](MaisO51/Chambers.lean) supplies
the full derivative. `slope_coordinates` identifies it at a stationary
bias as $v_1G_a-v_2G_t$ in the original signed coordinates. The
third component vanishes by `BiasBalance`. This checks the minus sign
when switching from signed interference to its magnitude.

Put $a_i=w_i^2$, $t=-w_1w_2$, $j_1=1$, $j_2=I$.
Scaling just one weight by a real $r$ at $r=1$ changes its squared
signal at rate $2a_i$ and the common interference magnitude at rate $t$.
The biases are fixed. `weight_equations` applies Fermat to the two
physical variations, giving for $i=1,2$

$$
2j_i a_iG_{i,a}+t(G_{1,t}+IG_{2,t})+4\lambda t^2=0.
$$

In each equation the other row contributes strictly positively, as
does the penalty. Thus $2a_iG_{i,a}+tG_{i,t}<0$ and $G_{i,a}<0$.
Subtracting gives $a_1G_{1,a}=I a_2G_{2,a}$. All three conclusions are
retained in `winner_rows`.

### Direct alternative to the two bias factorizations

The [bias proof](../results/opposite-global-bias-positivity.md)
requires the opposite strict direction when $-a<b\le0$ and $G_b=0$.
Here $s_*<b\le0$ forces $a>1$ by the formula for `bestShift`.
Write $h=a+b>0$ and $u=\max(h-t,0)$. Use the path in signed coordinates

$$
(a r^2,-tr,hr-ar^2).
$$

The change of bias has zero first-order cost at $r=1$. For either
compatible extension with origin and cross inactive, the two other
corner arguments scale as $hr$ and $(h-t)r$. Direct substitution
(`scale_formula`) gives the extension along the path for $r\ne0$ as

$$
C+(ar+1/r)M,\qquad
M=\frac{Sq h^3}{3a^2}+\frac{q^2(h^4-u^4)}{12ta^2},\qquad
C=\frac q3-\frac{Sq h^2}{a}-\frac{q^2(h^3-u^3)}{3ta}.
$$

In this expression use $u=h-t$ on the active branch and zero on the
inactive branch. The first term of $M$ is positive and $0\le u\le h$.
The derivative at one is $(a-1)M>0$. `nonpositive_direction` transfers
it to the original scalar error using agreement of first derivatives
at the base point. No assumption about staying in one chamber near
$r=1$ is made. In particular the proof includes $b=0$, $h=t$ and
their intersection. This contradicts the negative direction at a
winner and proves strict positivity for both outputs.

## 3. Equality, ordering and interfaces

[OrderedCharts.lean](MaisO51/OrderedCharts.lean) proves the
[equality restriction](../results/unequal-importance-antipodal-exclusion.md)
and the [six-chart reduction](../results/algorithmic-coverage-audit.md).

| Source condition | Exact correspondence |
|---|---|
| Winner of the original expectation, off the axes | `winner_bias_positive` assumes only `Admissible p`, `Winner p z` and `¬ Axis z` from [Model.lean](MaisO51/Model.lean). The sign comes from `winner_sign`. |
| Equal magnitudes | The signals coincide, so `balance_unique` identifies the biases. The signal slopes then agree. Cancelling the strictly negative common product $aG_a$ in the stationarity identity forces $I=1$. No converse is claimed. |
| Original feature labels | `winner_swap_order` compares to the exchanged configuration and gives $(I-1)(F_2-F_1)\le0$. At $I=1$ it is vacuous. No importance order is imposed on the weights. |
| Decreasing squared signals | `InOrderedChart` uses output one as strong for $w_2^2\le w_1^2$ and output two only for $w_1^2<w_2^2$. Write $a,c$ for the ordered signals. `chart_rows` gives $0<c\le t\le a$ and $t^2=ac$. These are the physical variables of the source with $\rho=a$ and ratio $t/a$. |
| Strong output | If $b\ge t$ then the weak affine center is at least the strong one. By `affine_iff` both would be affine. Their error sum would be $v(1+(a+c-1)^2)\ge v$, contradicting `off_axis_budget`. Hence `strong_below` gives $0<b<t$. The double corner is strictly positive since $a\ge t$. |
| Canonical chart | `six_indices` lists six distinct labels. `canonical_chart` proves existence and uniqueness of the index for each winner. `physical_codes` agrees with `activeCorner` in [Phases.lean](MaisO51/Phases.lean), in bias, signal, cross, double order. A zero counts as active. |

For weak bias $d>0$ the conditions in `weakKind`, `weak_code_exact` and
`chart_seams` give the following partition.

| Bias range | Code | Chart |
|---|---|---|
| $d<t-c$ | `++--` | Mixed |
| $t-c\le d<t$ | `++-+` | Common |
| $t\le d$ | `++++` | Affine with $d=\mu(1-c+t)$ |

At $c=t$ the mixed range is empty. These are labels of configurations,
with no assertion that every chart contains a winner at a given parameter.

## 4. Replay and adverse checks

Run from the problem directory in the shared pinned Lake environment.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_11_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_11_charts.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Chart audit failed" }
```

The [driver](../experiments/run_m9_11_lean.py) rebuilds the 17 prior modules
and four additions with Lean 4.19.0 and warnings as errors. Per-compiler
logs record output, diagnostics, elapsed time, CPU, current and peak
memory and exit status. The [checker](../experiments/check_m9_11_charts.py)
replays the [9.10 receipt](../certificates/milestone-9-10-sign-v1.json)
and compares the [9.11 receipt](../certificates/milestone-9-11-charts-v1.json).
The 51 new declarations include 34 theorems. Axiom inspection permits only
`propext`, `Classical.choice` and `Quot.sound` for the classical real
analysis, quotient constructions and extensionality used here.

The 46 negative controls remove 32 clauses, corrupt seven boundary,
uniqueness or stationarity conditions, introduce a proof placeholder,
forge two axiom reports and truncate four transcripts. Independent
exact integration checks 243 scaling cases, 81 each below, at and above
$t=h$. Here $r\ge1$ keeps the origin inactive, so the actual loss
equals the extension tested. Direct corner evaluations check 115 positive
weak biases across 25 ordered pairs of integer magnitudes, including 20
mixed, 45 common and 50 affine cases. These finite tests supplement the
universal proofs. No random seed or numerical tolerance is used.
