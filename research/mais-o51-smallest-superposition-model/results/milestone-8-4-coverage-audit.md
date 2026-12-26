# Milestone 8.4 — Attainment, symmetry and complete candidate coverage

**2026-12-24 · Verified at the scope of §§1–2 of the [master theorem](milestone-8-3-master-theorem.md).**
For every $0<S<1$, $I>0$, $\lambda>0$ in the [original problem](../PROBLEM.md),
the optimal axis families are exact, the minimum is attained and the union
of those axes and the off-axis candidate relation contains every winner.
Every retained off-axis point has its stated physical loss and is stationary.
The [losing stationary mergers](stationary-branch-mergers.md) show why
stationarity alone cannot establish global optimality. The value
comparison and winner recovery are the next audit.

The [register](milestone-8-2-theorem-register.md) entries audited here are
LAW, AXIS, SCALAR, EXIST, MOMENT and CHART. The argument uses neither
sign exclusion, a selected optimizer, an inverse stationary map nor
finiteness of the critical locus as a premise. It retains the two
corrections in [8.1](milestone-8-1-reconciliation.md) concerning coercivity
and dropped biases. No change to the master theorem or solver is required.

## 1. Reconstruct the loss and axes

Put $q=1-S$, $\mu=q/2$, $v=q/3-\mu^2>0$. Integrating against the atom
and the uniform component gives $\mathbb E X=\mu$, $\mathbb E X^2=q/3$.
For $a=w_1^2$, $c=w_2^2$, $z=w_1w_2$ define
$F(\alpha,z,b)=\mathbb E[(X-(\alpha X+zY+b)_+)^2]$. The joint input law
is a product of identical measures. Exchanging the dummy inputs in the
second error gives exactly

$$
J=F(a,z,b_1)+I F(c,z,b_2)+2\lambda ac,\qquad ac=z^2 .
$$

Simultaneous reversal fixes $a,c,z$ pointwise. For the feature exchange
$\tau(w_1,w_2,b_1,b_2)=(w_2,w_1,b_2,b_1)$ we have

$$
 I J_{S,1/I,\lambda/I}(\tau\theta)
 = I F(c,z,b_2)+F(a,z,b_1)+2\lambda ac=J_{S,I,\lambda}(\theta).
$$

The exchange is an involution and the multiplier is positive. Both
directions of optimality and all equalities survive. At $I=1$ a swap
can give another orbit. A single weight reversal need not preserve loss:
at $S=1/2$, $I=1$, zero biases, weights $(1,1)$ cost $1/3+2\lambda$,
whereas $(1,-1)$ cost $2\mathbb E[\min(X,Y)^2]+2\lambda=1/12+2\lambda$.

If $w_2=0$, the second unweighted error is
$v+((b_2)_+-\mu)^2$. Equality at $v$ forces $b_2=\mu>0$. A zero
first error forces $(ax+b_1)_+=x$ throughout $(0,1)$ by continuity
and $q>0$, hence $a=1,b_1=0$. These choices attain the lower bound.
The other axis follows by exchange. With $A=\min(1,I)v$, the complete
axis optimum consists of $(\pm1,0,0,\mu)$ for $I\le1$ and
$(0,\pm1,\mu,0)$ for $I\ge1$, taking both at equality.
At both weights zero the best possible value is $(1+I)v>A$.
In particular every minimizing orbit has exactly two sign representatives.

## 2. Attainment from an independent scalar calculation

Fix $\alpha>0$ and condition on the nuisance input. The shift is
$s=b+zY$ and $H(s)=\mathbb E[(X-(\alpha X+s)_+)^2]$. Directly from
the length $e=1+s/\alpha$ of the active uniform interval,

$$
 H(s)=
 \begin{cases}
 q/3 & s\le-\alpha,\\
 q[1/3-\alpha e^2+\alpha(\alpha+1)e^3/3]&-\alpha\le s\le0,\\
 v(1-\alpha)^2+(s-(1-\alpha)\mu)^2&s\ge0 .
 \end{cases}
$$

For the middle line the inactive integral is $q(1-e)^3/3$ and the
active one is $q\int_0^e(1-e+x-\alpha x)^2\,dx$. The atom contributes
zero there. The last line for $s\ge0$ includes its squared bias.
The pieces agree in value and first derivative at both endpoints.

For $0<\alpha\le1$ the middle expression decreases on $0<e<1$,
since its derivative in $e$ is $q\alpha e((\alpha+1)e-2)$. The last
piece attains its unique minimum at $(1-\alpha)\mu$, including $s=0$
when $\alpha=1$. For $\alpha>1$ put $e_*=2/(\alpha+1)\in(0,1)$.
On the middle piece the exact excess over its value at $e_*$ is

$$
 \frac{q\alpha(\alpha+1)}3(e-e_*)^2(e+e_*/2).
$$

This is strictly positive at $e=0,1$ and the last piece increases
for $s\ge0$. Thus the minimum is unique. At $\alpha=0$ the best
constant is $\mu$, achieved uniquely at $s=\mu$. This proves the
[scalar lower bound](scalar-reduction-theorems.md) independently,

$$
 F(\alpha,z,b)\ge
 \begin{cases}
 v(1-\alpha)^2,&0\le\alpha\le1,\\
 q(\alpha-1)^2/[3(\alpha+1)^2],&\alpha>1.
 \end{cases}
$$

For $z\ne0$ equality would require $b+zY$ to be the same unique shift
almost surely, impossible because $q>0$.

On $K=\{J\le A\}$, nonnegativity gives $F_1\le A\le v$ and
$F_2\le A/I\le v$. Write $\rho=\sqrt{3v/q}=\sqrt{1-3q/4}<1$.
For each squared weight $\alpha>1$ we obtain
$(\alpha-1)/(\alpha+1)\le\rho$, hence $\alpha\le U=(1+\rho)/(1-\rho)$.
The same bound holds for smaller signals. Consequently $\lvert z\rvert\le U$
even if one weight tends to zero. Each $b_i\le-2U$ would make an
output identically zero, costing $q/3>v$. The joint atom gives
$S^2(b_i)_+^2\le v$. All four variables are bounded, uniformly over
positive penalties at fixed $S,I$. The loss is continuous by dominated
convergence on bounded parameter neighborhoods. The closed set $K$
contains the optimal axes, hence is nonempty compact. Its minimum is global.
This argument covers escaping weights and both bias tails without
assuming global coercivity or prior existence.

## 3. Independent off-axis integral and differentiability

Let $t=\lvert z\rvert>0$, $\sigma=\operatorname{sign}(z)$, $a>0$ and
$c=t^2/a$. For the representative $w_1>0$ the inverse is
$(\sqrt a,\sigma t/\sqrt a)$. On each sign component the Jacobian
determinant of $(w_1,w_2)\mapsto(a,t)$ is $2\sigma w_1^2\ne0$.
Stationarity is therefore equivalent in the two coordinate systems.
The axes stay separate.

Choose $P$ to be the continuous primitive of $H$ in §2 with
$P(-\alpha)=0$. Conditioning first on $Y$ gives

$$
 F(\alpha,z,b)=S H(b)+\frac{q}{z}\,[P(b+z)-P(b)] .
$$

For $z<0$ both integration limits and the sign of the denominator matter.
The first two corner signs choose the branch at $b$, the last two
the branch at $b+z$. This expression avoids differentiating the squared
moment in the master theorem. Its coefficients follow by integrating
a cubic in one shift.

The branches of $H$ agree in value and shift derivative on $s=-\alpha,0$.
Differentiating their shared endpoint values along either boundary
then shows equality of their partial derivatives in $\alpha$ as well.
The same argument applies to $P$ since $P_s=H$. Thus the composed loss
is continuously differentiable for $\alpha>0,z\ne0$. This proof applies
at intersections of boundaries since the terms at the two endpoints
match separately. It requires no second derivative at a corner.

As a second check, the moment in the theorem integrates the squared
prediction over the four parts of the product law. Integrating once
gives cubic differences divided by three times the corresponding slope,
and twice gives the alternating fourth-power difference divided by
$12\alpha z$. The origin contributes $S^2(b_+)^2$.
Its signal derivative is zero. The bounded-input derivative of the
full moment is $2\mathbb E[X(\alpha X+zY+b)_+]$, exactly the cross
term subtracted in the squared error. Both derivations therefore
compute the same original loss.

## 4. Exhaustive joint corner partition

Normalize the corner values by $t>0$. For $r=a/t$ the two signals
in these units are $r$ and $1/r$. Independently for each output with
normalized signal $u$, sort the four bias knots
$0,-u,-\sigma,-u-\sigma$. Their order changes only at $u=1$.
The three choices $r=1/2,1,2$ therefore represent the **entire**
order partition, with no assumption on $S,I,\lambda$.
At every knot allow both signs for each zero. Between successive knots
the signs are fixed. This proves why the finite enumeration is exhaustive.

| Ratio | Distinct knots per output | Bias intervals and points per output | Joint strata per sign |
|---|---:|---:|---:|
| $r<1$ | 4 | 9 | 81 |
| $r=1$ | 3 | 7 | 49 |
| $r>1$ | 4 | 9 | 81 |

There are $2(81+49+81)=422$ strata, including $2(16+9+16)=82$
with a zero corner in **both** outputs. The counts below refer to
descriptions of parameter and bias positions before stationarity.

| Closed chart descriptions of one position | Number of strata |
|---:|---:|
| 1 | 132 |
| 2 | 192 |
| 4 | 88 |
| 8 | 8 |
| 16 | 2 |

The total is 964 incidences. Every one of the 72 code pairs in the
[generator](../experiments/algebraic_candidates.py) occurs. Exactly 68
admit all strict inequalities. For either sign the ambiguous middle
corner order for the second output reverses the order for the first.
Thus two identical middle-split codes can only occur together at equal
signals with both middle corners zero in each output.

| Interference | Boundary-only pairs, same code on both outputs | Forced location |
|---|---|---|
| Positive | `--++` twice or `-+-+` twice | $a=c=t,\ b_1=b_2=-t$ |
| Negative | `++--` twice or `-+-+` twice | $a=c=t,\ b_1=b_2=0$ |

Each location has four compatible scalar descriptions in each output.
The code checks values and all three first derivatives before specialization
at each scalar boundary. Across both signs there are 12 single-zero
patterns and two double-zero patterns. Comparing all extensions to one
representative in each pattern requires $12+2(4-1)=18$ comparisons.
The chain rule then covers simultaneous changes in both outputs. These
statements concern first derivatives in the full open off-axis domain,
even when a particular closed description has empty interior.

## 5. Additional result — the four boundary-only systems have no stationary root

**Verified analytic exclusion.** At either forced location let the first
prediction be $t g_+$ with $g=X+Y-1$ for the positive sign and $g=X-Y$
for the negative sign. The second prediction exchanges the two inputs.
Write

$$
G=\mathbb E[g_+],\quad B=\mathbb E[X\mathbf1_{g>0}],\quad
D_2=\mathbb E[g_+^2],\quad M=\mathbb E[Xg_+].
$$

Half the first bias derivative is $tG-B$. At the only possible atom
on the activation boundary, $X=Y=0$ for negative interference, the
target is zero and the derivative exists and vanishes. For the scale
variation use weights $(\sqrt t,\sigma\sqrt t)$ with both biases
$-t$ or both zero as appropriate. Half the derivative of the total
loss along that feasible curve is
$(1+I)(tD_2-M)+2\lambda t$.

Integrating over $1-x<y<1$ or $0<y<x$ on the square, and adding the
active $Y=0$ edge in the negative case, gives

| Sign | $G$ | $B$ | $D_2$ | $M$ |
|---|---|---|---|---|
| Positive | $q^2/6$ | $q^2/3$ | $q^2/12$ | $q^2/8$ |
| Negative | $Sq/2+q^2/6$ | $Sq/2+q^2/3$ | $Sq/3+q^2/12$ | $Sq/3+q^2/8$ |

Since $G>0$, bias stationarity forces $t=B/G$. For the positive sign
this is $2$, giving $tD_2-M=q^2/24>0$. For the negative sign it is
$(3S+2q)/(3S+q)$, giving

$$
 tD_2-M=\frac{q^2(5S+q)}{24(3S+q)}>0 .
$$

Both contradict scale stationarity. The [triangle check](../experiments/check_m8_4_double_corners.py)
recomputes these integrals and compares both derivatives in all eight
compatible scalar extensions. This exclusion applies only to the two
forced locations. It excludes neither a general activation interface
nor a double knot in just one output. Keeping all 72 systems is valid.
The four redundant descriptions do not contribute even losing stationary
roots. No minimality claim is made about the other 68 systems. In particular,
68 is a count of code pairs admitting strict corner signs, not a count
of phases or of systems known to attain the minimum.

## 6. Denominator, equations and implementation correspondence

In the conditional formula the powers of $\alpha$ in $H$ range from
$-2$ through $2$ by the cubic in §2. Integrating in $s$ preserves the
lower bound and can raise the maximum to three through evaluation
at $s=-\alpha$. For a monomial $\alpha^i s^j$ on the middle piece,
$i+j\le2$, so $i+j+1\le3$. Only $z^{-1}$ can occur as a negative
power of $z$. The numerical denominators divide 12 by the displayed
cubic and its primitive. Substitution of $\alpha=a$ or $t^2/a$,
$z=\sigma t$ thus yields minimum exponents at least $-3$ in $a$ and
$-5$ in $t$. Consequently $D=12a^3t^5$ clears all denominators and
is strictly positive. For the full off-axis loss $H_{\rm net}$ set
$N=DH_{\rm net}$. The product rule gives

$$
\begin{aligned}
aD\,\partial_a H_{\rm net}&=aN_a-3N,\\
tD\,\partial_t H_{\rm net}&=tN_t-5N,\\
D\,\partial_{b_i}H_{\rm net}&=N_{b_i},\\
D(H_{\rm net}-u)&=N-uD .
\end{aligned}
$$

The inequalities specify polynomial extensions of a differentiable
unconstrained loss. On an activation boundary one must still set the
full gradient to zero. The formulas never divide at an axis.

The [checker](../experiments/check_m8_4_coverage.py) constructs the original
[production candidate relation](../solver/critical_minimizer_graph.py)
and separately forms its expected polynomials from the continuous
primitive in §3. For each of the 72 clauses it compares all 16 tests. These consist of
one sign equality, two strict positivity conditions, four differentiated
equations, eight closed corner conditions and one value equation.
Multiplication of each corner by $a>0$ preserves its inequality.
All 1,152 expressions and relation types matched. The comparison includes
all parameter symbols, both biases and the candidate value. No parameter
grid is used to infer a polynomial identity.

## 7. Reproduction and scope

From the problem directory in the repository environment, use a fresh
ignored log directory per full replay. The [receipt](../certificates/milestone-8-4-coverage-v1.json)
records counts and source hashes. The full check compares against it by
default. These commands use Python 3.13.4 and the
[pinned dependencies](../requirements-m7.txt), including SymPy 1.14.0,
python-flint 0.9.0 and z3-solver 4.16.0.0. Arithmetic is exact and
deterministic. There are no tolerances, seeds or optimization timeouts.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$logs = "experiments/output/m84-" + [guid]::NewGuid().ToString("N")
& $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B experiments/check_m8_4_coverage.py
& $py -B experiments/check_m8_4_double_corners.py
~~~

The full run and fresh replay both exited successfully. The main checker
rejected 13 false controls, including a dropped boundary-only code,
a strict corner in place of a closed one and an altered value equation.
The triangle check also rejected omission of the active edge.
The independent parts are the mathematical derivation, corner enumeration
and expected expressions. The checks share SymPy and inspect the existing
generator and graph. They do not establish library correctness or replace
an external review.

**Next obligation, 8.5.** Check the least-value predicate in both directions,
the inverse solver's denominators and feature ordering, reconstruction
of every tied root, and the count after removing duplicate descriptions.
The present audit ends at candidate coverage.
