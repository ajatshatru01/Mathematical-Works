# Milestone 9.10 — Off-axis winners have opposite signs

**Verified in Lean.** For every $0<S<1$, $I>0$, $\lambda>0$ and
$z=(w_1,w_2,b_1,b_2)\in\mathbb R^4$, if $z$ globally minimizes the physical
loss and $w_1w_2\ne0$, then $w_1w_2<0$.

The theorem `winner_sign` in [SignExclusion.lean](MaisO51/SignExclusion.lean)
proves the sign clause of `WinnerTarget` in [Targets.lean](MaisO51/Targets.lean).
It resolves step 1 of section 3.1 of the
[master theorem](../results/milestone-8-10-master-theorem.md).
The proof below replaces the residual polynomial covers in the
[earlier argument](../results/milestone-4-sign-exclusion.md) with a direct
comparison of conditional losses. This follows the direct-proof option in
the [9.9–9.10 plan](milestone-9-1-baseline.md). The improvement uses an
implicitly chosen bias. It makes no assertion that the earlier explicit
bias translation wins at every point or that the earlier certificates were
replayed in Lean. Bias positivity for the winning sign remains a 9.11 claim.

## 1. Scope and dependencies

| Source statement | Lean correspondence |
|---|---|
| Independent inputs, each with mass $S$ at zero and density $q=1-S$ on the unit interval | `inputLaw` and `jointLaw` in [Model.lean](MaisO51/Model.lean). Write $\mu=q/2$ and $v=q/3-\mu^2$. |
| Arbitrary physical parameters and configurations | `Admissible p` imposes the three parameter conditions above. `Winner p z` compares the original expected loss against **every** configuration. `¬ Axis z` excludes exactly zero product. No ordering of the weights, importance or biases is assumed. |
| Positive signal $a$ and positive interference $t$ | `scalarLoss S a t b` in [Reduction.lean](MaisO51/Reduction.lean) is the error for target $X$ and prediction $(aX+tY+b)_+$. The second output exchanges the input variables. |
| Conditional error and slope | $H(s)=\mathbb E[(X-(aX+s)_+)^2]$ and $R(s)=H'(s)/2$ are `conditionalLoss S a` and `residual S a`. [Scalar.lean](MaisO51/Scalar.lean) proves the formulas, differentiability and monotonicity on either side of `bestShift`. |
| Individual bias optimality | `BiasMin S a t b` quantifies over all real replacement biases. `winner_bias_min` varies one physical bias at a time and uses $I>0$. It assumes no uniqueness of the minimizer. |
| Closed branches and axis budget | `positive_branch` uses [Chambers.lean](MaisO51/Chambers.lean) at the actual corner signs, including zeros. `winner_sublevel` from [Attainment.lean](MaisO51/Attainment.lean) supplies the axis comparison. |

## 2. Corrected T38 barrier

[PositiveBarrier.lean](MaisO51/PositiveBarrier.lean) proves `positive_barrier`
for **all** $a,t>0$ and $b\le-a$. Put $F=F_S(a,t,b)$.

* When $b+a+t\le0$, $F-v=q^2/4>0$.
* When $b+t\le0$ and $b+a+t\ge0$, set $x=-(b+a)$, $y=-(b+t)$ and
  $z=b+a+t$. The [corrected identity](../results/milestone-8-2-lemmas.md) is

$$
12a^2t(F-v)=q^2\left(3xa^2+3y^2z+yz^2((z-2)^2+2)
                    +z^3((z-3/2)^2+3/4)\right).
$$

  In particular the right side retains one factor $q$ after division
  by $q$. For $z>0$ the last summand is positive. The dead case covers $z=0$.

* When $u=b+t\ge0$, direct completion of squares gives

$$
12t(F-v)=q\left[3q x + u\{4(u-3q/4)^2+3q(1-3q/4)\}
+qa\{(a+2u-3/2)^2+2(u-1/2)^2+1/4\}\right].
$$

Here $x=-(b+a)$. The last term is positive even at $u=0$. These cases
exhaust the lower region. Thus a competitive bias with $F\le v$ has $b>-a$.

## 3. Matching the atom and the uniform interval

[BiasComparison.lean](MaisO51/BiasComparison.lean) uses conditioning, then
a change of variables. For any signed $t\ne0$, with oriented integrals,

$$
F_S(a,t,b)=S H(b)+\frac q t\int_b^{b+t}H(s)\,ds.
$$

Take $t>0$ and an optimal bias $b>-a$. Differentiation by the fundamental
theorem of calculus and Fermat's theorem gives `bias_balance`

$$
0=2S R(b)+\frac q t\big(H(b+t)-H(b)\big).
$$

Write $s_*$ for `bestShift S a`. If $b\ge s_*$, the first term is
nonnegative and the second strictly positive. Hence $b<s_*$, $R(b)<0$
and $H(b+t)>H(b)$. Strict decrease on $[-a,s_*]$ forces $b+t>s_*$.
The intermediate value theorem on $[s_*,b+t]$ supplies a point $d$
with $b<d<b+t$, $d\ge s_*$ and $H(d)=H(b)$. This is `matched_endpoint`.

Changing the sign and using $d$ keeps the atom cost fixed. The two
uniform intervals share $[b,d]$. The remaining parts have the same
length $w=b+t-d>0$. Consequently

$$
F_S(a,t,b)-F_S(a,-t,d)
=\frac q t\int_0^w\big(H(d+u)-H(b-u)\big)\,du .
$$

## 4. Why reflection works, including every residual case

[ShiftReflection.lean](MaisO51/ShiftReflection.lean) proves the integrand
is nonnegative and strictly positive for $u>0$ when $b<0$.
For $s\ge-a$ write $B=q(a+1)/(2a^2)>0$, $s_-=\max(-s,0)$. The formulas
`conditional_hinge` and `residual_hinge` give

$$
\begin{aligned}
H(s)&=(1-a)^2v+(s+(a-1)\mu)^2-Ss_-^2-\tfrac23 B s_-^3,\\
R(s)&=s+(a-1)\mu+Ss_-+Bs_-^2.
\end{aligned}
$$

At the matched endpoints $H(d)=H(b)$, `balanced_slopes` proves

$$
(d-b)\big(R(b)+R(d)\big)=
\begin{cases}
 B(d-b)^3/3 & b<d\le0,\\
 S(-b)d+B(-b)^2(d-b/3) & b<0\le d,\\
 0 & 0\le b<d .
\end{cases}
$$

The first two expressions agree at $d=0$. The sum of the two slopes
is nonnegative and is positive when $b<0$. Moving the endpoints
outwards by $u\ge0$ preserves the affine sum and increases or preserves
the sums of the two negative parts and of their squares (`outward_hinges`).
This proves the same slope bounds while $b-u\ge-a$. Beyond that threshold
the left derivative is zero and the right derivative is strictly positive
because $d+u>s_*$. This also handles contact at $-a$.

Apply the mean value theorem to $H(d+u)-H(b-u)$ starting at zero.
Its derivative is $2(R(d+u)+R(b-u))$. The pointwise conclusion follows,
and `compare_windows` integrates it. The strict case has a positive
integrand at $w$ and continuous integrands on the whole interval.

In particular `residual_sign_trial` covers every $-a<b<0$ with an
optimal bias, including $b=-t$, both signal orders, $a=t$, and every
$0<S<1$. It does not need a budget bound for the other output.
There is no exceptional high-sparsity region left to subdivide.

## 5. Strict improvement in physical coordinates

For an off-axis point on the axis sublevel, put $a=w_1^2$, $c=w_2^2$ and
$t=w_1w_2$. The [importance argument](../results/milestone-5-unequal-participation.md)
is implemented as `off_axis_budget`. Since $F_1,F_2\ge0$ and $\lambda t^2>0$,

$$
\min(1,I)(F_1+F_2)\le F_1+IF_2
 < F_1+IF_2+2\lambda t^2\le\min(1,I)v.
$$

Thus $F_1+F_2<v$ for either importance order. If $t>0$ and both biases
are nonnegative, `positive_affine` and $t^2=ac$ give

$$
F_1+F_2\ge v((1-a)^2+(1-c)^2+2ac)=v(1+(1-a-c)^2)\ge v .
$$

At least one bias must therefore be negative. `positive_bias_comparison`
supplies two new biases. Neither scalar error increases and at least
one decreases strictly. The physical trial $(w_1,-w_2,b',d')$ preserves
the squared signals and penalty, so `positive_trial` gives a strictly
lower loss for every $I>0$. This contradicts global minimality.
The nonzero-product hypothesis now forces $w_1w_2<0$.

## 6. Reproduction and checks

Run from the problem directory with the shared pinned Lake project.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_10_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_10_sign.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Sign exclusion audit failed" }
```

The [driver](../experiments/run_m9_10_lean.py) builds the 13-module
[9.8 dependency chain](milestone-9-8-stationarity.md) and the four new
modules from source. The [checker](../experiments/check_m9_10_sign.py)
replays the [9.8 receipt](../certificates/milestone-9-8-stationarity-v1.json)
and compares the [9.10 receipt](../certificates/milestone-9-10-sign-v1.json).
Lean 4.19.0 uses warnings as errors. Per-compiler logs record the command,
output, errors, exit status and independently sampled elapsed time, CPU
and memory. All 28 new named declarations, including 25 theorems, are
audited for axioms. The permitted foundations are propositional
extensionality, quotient soundness and classical choice. The use of real
integration and existence arguments carries no claim of executable bias selection.

The checker rejects 23 missing clauses, five altered claims, a proof
placeholder, two forged axiom reports and four truncated reports.
Independent rational checks integrate first over $X$, splitting at its
activation threshold. Simpson integration over $Y$ is exact on each
cubic-or-lower piece split at shifts $-a$ and zero. The 144 dead,
192 single-corner and 96 edge checks include shared boundaries counted
in each applicable formula. At $S=1/2,a=t=2,b=-3$ the corrected scaled
gap is $19/2$. The historical formula gives $19$. The 39 strict reflected
windows test matching endpoints, contact at $-a$ and extension into the
dead tail. One wholly affine pair has equal errors, so unconditional
strictness would fail. The checks use no random seeds or numerical
tolerances. Universal conclusions rely on the Lean proofs.
