# Milestone 9.5 | Exact scalar minimum

**Verified in Lean.** [Scalar.lean](MaisO51/Scalar.lean) proves the
conditional branch formulas, the derivative and residual signs for
positive signal, the unique optimal shift for nonnegative signal, and
the two scalar bounds with all equality cases. The source is
[T1 of the scalar reduction](../results/scalar-reduction-theorems.md)
and [§1 of the master theorem](../results/milestone-8-10-master-theorem.md).
The four remaining conjuncts of [MasterStatement](MaisO51/Targets.lean)
are **unverified in Lean** at this stage.

## Domain and definitions

Fix $0<S<1$. Write $q=1-S$, $\mu=q/2$ and $v=q/3-\mu^2$ as in
[the baseline](MaisO51.lean). The [probability module](MaisO51/Probability.lean)
proves the moment identities and the decomposition of the marginal
law. Both $X$ and $Y$ have this law and are independent.
In [Reduction.lean](MaisO51/Reduction.lean), `conditionalLoss S a s` is
$H_a(s)=\mathbb E[(X-(aX+s)_+)^2]$. The real coefficient $a\ge0$
is a squared weight. There is no bound on the real shift $s$. The
signed cross coefficient $r$ and the bias $b$ in `scalarLoss S a r b`
are unrestricted reals. This also covers choices outside the physical
weight constraint $r^2=ac$.

## Integration and differentiation

`conditional_integral` separates $S(s_+)^2$ from the Lebesgue integral
with weight $q$. `residual` is the actual expectation of
$((a-1)X+s)\mathbf1_{aX+s>0}$. The active inequality is strict.
`residual_integral` accounts for the atom by $S s_+$. The conversion
from a closed interval to $(0,1]$ takes place only in the uniform term.

For $a>0$, write
$P(s)=q((a-1)^2/3+(a-1)s+s^2+(a+1)s^3/(3a^2))$.

| Shift | $H_a(s)$ | $h_a(s)$ | Lean proofs |
|---|---|---|---|
| $s\le -a$ | $q/3$ | $0$ | `conditional_dead`, `residual_dead` |
| $-a\le s\le0$ | $P(s)$ | $q(a+s)[a(a-1)+(a+1)s]/(2a^2)$ | `conditional_middle`, `residual_middle` |
| $s\ge0$ | $(1-a)^2v+(s-(1-a)\mu)^2$ | $s+(a-1)\mu$ | `conditional_live`, `residual_live` |

For the middle branch $t=-s/a\in[0,1]$. Below $t$ the squared
error is $x^2$, above it the error is $((1-a)x-s)^2$. They agree at
$t$. `affine_square_integral` integrates the latter polynomial and
`residual_affine` integrates the residual over $(t,1]$. The formulas
include both endpoints, so the two adjacent evaluations agree at
each interface. `conditional_deriv` combines the derivatives on the
closed pieces at each junction to give $H'_a=2h_a$ everywhere.
`residual_continuous` and `conditional_C1` prove continuity of the
residual and continuous differentiability of the loss for $a>0$.

## Optimization and equality

| Signal | `bestShift S a` | `scalarFloor S a` |
|---|---|---|
| $0\le a\le1$ | $(1-a)\mu$ | $(1-a)^2v$ |
| $a>1$ | $-a(a-1)/(a+1)$ | $q(a-1)^2/(3(a+1)^2)$ |

Call these $s_0$ and $f(a)$. For $a>0$, `bestShift_active` gives
$-a<s_0$. `shift_range` puts the second optimizer strictly between
$-a$ and $0$. `residual_neg` and `residual_pos` establish strict signs
on $(-a,s_0)$ and $(s_0,\infty)$. `residual_best` and `residual_zero_iff`
give precisely the zero set $(-\infty,-a]\cup\{s_0\}$.
`conditional_best` evaluates the optimizer directly.
`conditional_strict` uses strict decrease on $[-a,s_0]$ and strict
increase on $[s_0,\infty)$, comparing earlier plateau points with
$-a$. Thus `conditional_minimum` gives $H_a(s)\ge f(a)$ with equality
exactly at $s=s_0$. This direct calculation retains $q$ in the high
signal branch and needs no auxiliary coercivity estimate.

At $a=0$, `conditional_zero` proves $H_0(s)=v+(s_+-\mu)^2$.
Since $\mu>0$, only $s=\mu$ attains $v$. `conditional_continuous`
includes this case. The differentiability theorem assumes $a>0$.
At $a=1$ both adjacent branch calculations at $s=0$ give zero.
`scalarFloor_bounds` proves $f(a)<q/3$ and $f(a)=0$ iff $a=1$.

## Conditioning on the second feature

The 9.4 identity `scalar_condition` gives $F_S(a,r,b)=\mathbb E[H_a(b+rY)]$.
Continuity and compact support give integrability. Equality in the
integral bound forces $b+rY=s_0$ almost surely. `affine_ae_constant`
proves that a nonzero $r$ would make $Y$ constant, contradicting its
positive variance. This yields the following verified statements for
every $a\ge0$.

| Bound | Necessary and sufficient condition for equality | Lean result |
|---|---|---|
| $F_S(a,r,b)\ge f(a)$ | $r=0$ and $b=s_0$ | `scalar_minimum`, `scalar_strict` |
| $f(a)\ge v(1-a)_+^2$ | $a\le1$ | `scalarFloor_bounds` |
| $F_S(a,r,b)\ge v(1-a)_+^2$ | $a\le1$, $r=0$, $b=(1-a)\mu$ | `scalar_lower` |
| $F_S(a,r,b)\ge0$ | $a=1$, $r=0$, $b=0$ | `scalar_lower` and positivity of $v$, `scalar_zero_iff` |

`scalar_uncoupled` also proves $F_S(a,0,b)=H_a(b)$ for arbitrary real
$a$. The equality case for the joint scalar lower bound allows both
coefficients to vary. This does not assert uniqueness of a minimizing
bias at fixed nonzero $r$.

**Disproved variants.** At $a=1,s=-1$ the residual vanishes but the
loss is $q/3>0$, while $s_0=0$ gives zero. At $a=2,S=1/2$ the exact
minimum is $1/54$. Dropping $q$ would incorrectly give $1/27$.

## Reproduction and scope

Run from the problem directory in the pinned shared Lake environment.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_5_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_5_scalar.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Scalar audit failed" }
```

The [driver](../experiments/run_m9_5_lean.py) compiles seven local
dependencies and Scalar with warnings as errors, logging process IDs,
CPU and elapsed time, current and peak resident memory, output, errors
and exit status. The [checker](../experiments/check_m9_5_scalar.py)
replays the [9.4 checks](../certificates/milestone-9-4-reduction-v1.json)
and compares the [9.5 receipt](../certificates/milestone-9-5-scalar-v1.json).
The 27 new negative controls cover 21 omitted clauses, two false
variants, a placeholder, two forbidden axiom reports and an incomplete
audit. These checks supplement the Lean proofs and correspondence
review. All 35 named declarations including 31 theorems have
`#print axioms` inspections. The permitted foundations are propositional
extensionality (`propext`), classical choice (`Classical.choice`) and
quotient soundness (`Quot.sound`). No constructive algorithm is claimed.

The next obligation is 9.6, covering the exact axis families, continuity,
compactness of the relevant sublevel and global attainment.
