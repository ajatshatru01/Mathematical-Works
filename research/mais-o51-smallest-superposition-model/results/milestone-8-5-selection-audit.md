# Milestone 8.5 · Global selection and physical recovery

**2026-12-24 · Verified under the cited dependencies.** This audits §3 of the
[master theorem](milestone-8-3-master-theorem.md) and the ordered inverse
point selector. All formulas concern independent inputs with law
$S\delta_0+qU[0,1]$, $0<S<1$, $q=1-S$, $I,\lambda>0$.
Set $\mu=q/2$, $v=q/3-\mu^2$, $A=\min(1,I)v$. Write $F_i$ for the two
unweighted squared errors, $t=|w_1w_2|$, and $J=F_1+IF_2+2\lambda t^2$.
Only simultaneous weight reversal identifies representatives.

## 1. The minimum and every tie

The [coverage audit](milestone-8-4-coverage-audit.md) gives attainment,
an axis minimum $A$, and a relation $\mathcal C_p(x,u)$ with two properties.
Each tuple describes a physical off-axis point of value $u$. Every off-axis
global minimizer occurs. These suffice even if losing stationary sets have
positive dimension.

The [minimum predicate](../solver/critical_minimizer_graph.py) uses separately
bound variables for the axis value, a witness at $u$, and a cheaper challenger.
On the parameter domain its conditions are

$$
u\le A,\qquad u=A\ \lor\ \exists x\,\mathcal C_p(x,u),\qquad
\neg\exists y,h\,(\mathcal C_p(y,h)\land h<u).
$$

The actual minimum satisfies all three. Conversely the middle condition
gives attainment, so $u$ cannot be smaller. If it were larger, the minimum
would lie strictly below $A$ and have an off-axis witness forbidden by the
last condition. This proves uniqueness of the value $m$ and permits equality
in all chambers. The off-axis winner relation retains **every** $x$ at $m$.
Take the set union in $x=(\sigma,a,t,b_1,b_2)$ across closed codes. With
$a=w_1^2>0$ and $\sigma=\operatorname{sign}(w_1w_2)$ the two lifts are

$$
(\sqrt a,\sigma t/\sqrt a,b_1,b_2),\qquad
(-\sqrt a,-\sigma t/\sqrt a,b_1,b_2).
$$

Either lift recovers $x$ uniquely, so repeated seam descriptions give one
orbit. The [ray graph](../solver/critical_graph_ray.py) adds axes only when
$m=A$. Its sentinel $\sigma=t=0$ with $(a,b_1,b_2)=(1,0,\mu)$ for $I\le1$
or $(0,\mu,0)$ for $I\ge1$ gives two signs of the active unit weight per
eligible feature. Never divide by $\sqrt a$ on that branch. Both weights zero
cost at least $(1+I)v>A$. Thus for $n$ distinct off-axis winning orbits the
physical count is

$$2\left[n+\mathbf1_{\{m=A\}}(1+\mathbf1_{\{I=1\}})\right].$$

Swapping unequal magnitudes at $I=1$ gives a distinct orbit. Neither a
Hessian test nor a tie-breaking rule enters this proof.

## 2. Why the reduction keeps all winners

Off axis at a winner,
$F_1+F_2\le(F_1+IF_2)/\min(1,I)<v$. Both biases are individually optimal.
This is precisely the unweighted budget used by the
[sign argument](milestone-4-sign-exclusion.md) and its
[transfer](milestone-5-unequal-participation.md). At equal magnitudes with
positive interference, the scalar problems coincide. Choose identical
minimizing biases. Any common prediction costs at least
$\mathbb E[(X-Y)^2]/2=v$ in total. Two nonnegative biases with positive
interference also fail by the centered affine bound below.

For unequal magnitudes a dead target costs $q/3>v$. The
[corrected barrier](milestone-8-2-lemmas.md) includes the missing factor
$q$ in T38. The [Peano comparison](corrected-peano-identity.md) applies to
nonnegative biases and, using the one-sided curvature condition, to
$-\alpha<b\le-t$ for signal $\alpha$. The remaining negative bias satisfies
$-\min(\alpha,t)<b<0$. The [replay](../experiments/check_m8_5_reductions.py)
checks both relative orders and all four translated corner patterns on each
side of $S=4/5$. In the upper band the coupled bounds use the other loss
and the same unweighted budget. With $x=\min(\alpha,t)/\max(\alpha,t)$
and $y=-b/\min(\alpha,t)$, the six orderings of $x,1-y,5q$ include ties.
For clarity, set $r=\max(\alpha,t)$ and
$P=((\alpha/r)X+(t/r)Y-xy)_+$. Differentiating in the additive shift
before substitution gives $D=2\mathbb E P$ and $N=2\mathbb E[X\mathbf1_{P>0}]$.
Both are positive by the event $Y=0,X>xy/(\alpha/r)$, so bias stationarity
sets $r=N/D$. Writing $M=\mathbb E[P^2]$ and $B=\mathbb E[XP]$, the
strict translated gain test is $N(M-M')-2D(B-B')>0$ after removing
the positive factor $r/D$. The primes use negative interference and
shift $-xy+(t/r)q$. An inapplicable chamber can be discarded only by
a strict sign contradiction. The ordered distances have the form
$(u,uv_0,uv_0z)$ with positive factors, so stripping common monomials
there preserves signs.
In the remaining weak case, nonnegative translated bias and a failing
midpoint force $xy\le q<2xy$. The substitution $q=xy(1+u)$ uses the
neighboring chamber at $u=0$ and the midpoint at $u=1$.

The integer Bernstein test rounds coefficient bounds outward. Midpoint
subdivision preserves enclosure and stays within signed 64-bit range
with scale $2^{53}$. Floating scores only select the split axis. A leaf
requires a strictly positive lower bound for one sufficient test. The two
bands returned 85 and 92 leaves. A negative constant was rejected.
Each surviving bias has a nonworsening opposite-sign trial, strict for at
least one coordinate. To change interference in both outputs, reverse
**one** weight and change the biases together. Reversing both weights
preserves interference. The positive importances preserve the improvement.

For negative interference, [T2](scalar-reduction-theorems.md) gives
$F_{i,t}>0$ at live optimal biases. Logarithmic variation of weight
magnitude $i$, with $j_1=1,j_2=I$ and $\alpha_i=w_i^2$, gives

$$2j_i\alpha_i F_{i,\alpha}+t(F_{1,t}+IF_{2,t})+4\lambda t^2=0.$$

Thus $F_{i,\alpha}<0$ and $2\alpha_i F_{i,\alpha}+tF_{i,t}<0$.
The [two factorizations](opposite-global-bias-positivity.md) replayed above
give the opposite strict sign for live stationary $b_i\le0$, including zero.
Hence both biases are positive. At equal magnitudes [B2](directive-foundations-2026-11-28.md)
makes the biases identical. Varying $a$ at fixed $t$ gives
$(1-I)F_\alpha=0$, forcing $I=1$.

## 3. Ordered coordinates and endpoints

Order the signals as $\rho,\rho d^2$ with $\rho>0$, $0<d\le1$, $t=\rho d$.
Divide $J$ by the strong feature importance $M$. The weak importance and
penalty become $w,L$. Orientation 0 uses $(M,w,L)=(1,I,\lambda)$.
Orientation 1 uses $(I,1/I,\lambda/I)$ and requires $d<1$.

If $b_s\ge t$, stationarity centers it at $\mu(1-\rho+t)$.
The weak centered bias is at least as large, hence also feasible in the
affine region and stationary. B2 forces this weak optimum. With signals
$a,c$ the unweighted sum is $v[(a+c-1)^2+1]\ge v$, impossible.
So the strong code is ++-+ with $b_s=\rho d f$, $0<f<1$.
The [ordered partition](algorithmic-coverage-audit.md) follows from the weak
knots $t-\rho d^2,t$.

| Weak code | Bias | Extra conditions |
|---|---|---|
| ++-- | $\rho d(1-d)g$ | $d<1,\ 0<g<1$ |
| ++-+ | $\rho d(1-d+dg)$ | $0\le g<1$ |
| ++++ | $\mu(1-\rho d^2+\rho d)$ | $b_w\ge t$, no $g$ |

The common chart owns the lower knot and the affine chart the upper.
At $d=1$ only the common chart can win by identical optimal biases.
Its weak bias derivative in $g$ is $\rho d^2>0$ even there.
These conventions give one shape per orbit. Recover the ordered weights
as $(\sqrt\rho,-d\sqrt\rho)$, reverse feature order for both weights and
biases in orientation 1, and include simultaneous reversal.

## 4. Inverse equations in both directions

The [independent derivation](../experiments/check_m8_5_inverse.py) integrates
the conditional primitive from 8.4, differentiates in the raw signal and bias
before substitution, and checks 12 components for each weak code against
the [moment formulas](../experiments/check_unequal_stationary_maps.py).
In ordered coordinates put

$$
F_i=K_i-2\rho B_i+\rho^2 A_i,\qquad
J/M=K-2\rho B+\rho^2 T,
$$
$$
K=K_s+wK_w,\quad B=B_s+wB_w,\quad
T=A_s+wA_w+2Ld^2>0.
$$

Here $K_s=q/3$ and $K_w=q/3$ except for the centered affine weak output,
where $K_w=v$, $B_w=vd^2$, $A_w=v(d^4+d^2)$.
Write $F_{i,b}=\rho D_i-N_i$ and $D=D_s,N=N_s$. With $Z=X-dY+df$,
$D=2\mathbb E[Z_+]$ and $N=2\mathbb E[X\mathbf1_{Z>0}]$ are positive on
account of $Y=0,X>0$. Strong stationarity gives $\rho=N/D$.
Set $U_i=D F_{i,\alpha}$ evaluated at this scale. The remaining equations are

$$
ND_w-DN_w=0,\qquad U_s-wd^2U_w=0,\qquad NT-DB=0.
$$

They express weak bias stationarity (automatic after centering), variation
of the strong signal at fixed $t$ and biases, and scale stationarity.
For the last equation use the chain rule with zero bias derivatives.
Conversely the biases so reconstructed are stationary, and the two signal
directions span the physical plane since only the scale direction changes
$t$. This argument uses full physical coordinates even at $d=1$ and the
knots. The mixed coordinate factor $1-d$ is positive wherever used.
The checked first derivatives match at the lower knot. At common $g=1$
put $W=\mu(1-\rho d^2+\rho d)-\rho d$. The common minus centered affine
loss is $W^2$, its signal partial difference is $-2\mu W$, and the common
bias derivative is $-2W$. Stationarity forces $W=0$ for this seam.

At a root $J=M(K-NB/D)$. The [selector](../solver/inverse_critical_selector_v2.py)
requires $0\le J\le A$, $U_s,U_w<0$, the strict unweighted budget, and
$(I-1)(F_2-F_1)\le0$ in **original** feature order, by comparison with the
swapped configuration. The last two tests use $D^2F_i$ and the affine guard
is $q(D-Nd^2+Nd)-2Nd\ge0$. Other rational tests clear only positive
constants and powers of $d$. Each filter is necessary at every winner.
Each surviving root has the claimed physical loss. This suffices for §1
even if some losing stationary points are removed.

## 5. Descent, equality and counting

Starting at $A$, a strict improvement decreases the best value.
An exhausted chart stays exhausted as that value decreases. Critical
values are finite because the stationary set has a finite semialgebraic
partition into connected smooth cells, and zero gradient makes the loss
constant on each. This proves termination given terminating exact decisions.
[Unknown results](../solver/exact_real_decision.py) require fallback,
never an inference of infeasibility. A second pass queries equality in
**every** chart, including earlier charts and the case of no descent.

[Fiber recovery](../solver/algebraic_fiber_v2.py) blocks the entire shape
tuple after each sample. A further solution at the enumeration limit
triggers cylindrical algebraic decomposition on the original unblocked
fiber. Fixed algebraic coefficients are held fixed during lifting.
Distinct zero-dimensional sections count once. The disjoint ownership
in §3 permits addition across ordered charts.

The degree check independently recovers $1568,384,343$ for mixed,
common and affine using inverse interference, normalized biases and
the signal ratio (reciprocal convention for affine). Clearing powers
of the nonzero ratio preserves local roots. **Conditional on** the
[complex isolation proof](finite-minimizing-fibers.md), the isolated-root
Bézout bound gives $4+4(1568+384+343)=9184$ including both orientations,
both signs and at most four axes. The complex asymptotic argument and
general CAD implementation remain separate review items. Neither is
needed for the minimum predicate in §1.

## 6. Evidence and reproduction

| Receipt | Verified scope |
|---|---|
| [Reductions](../certificates/milestone-8-5-reductions-v1.json) | 16 residual cases, corrected barrier and opposite-bias identities |
| [Inverse](../certificates/milestone-8-5-inverse-v1.json) | 36 symbolic comparisons, first derivatives, both seams, equality and degree products |
| [Selection](../certificates/milestone-8-5-selection-v1.json) | 18 quantified fixtures, six axis inputs, three synthetic recoveries, enumeration limits and M1 transport |
| [Filters](../certificates/milestone-8-5-filters-v1.json) | 98 polynomial comparisons over all shape variables at $(2/5,7/4,1/73)$ |

The [selection tests](../experiments/check_m8_5_selection.py) reject omitted
ties, wrong counts and incomplete recovery. Synthetic relations test control
flow only. Nine distinct roots including one repeated root were recovered
with limits 0, 8 and 9. For $(1/2,1,1/100)$ exact polynomial remainders
and root isolation place the [known winner](milestone-1-independent-proof.md)
in orientation 0 common alone, with the recorded scale and value.
Its global exclusion of competitors is inherited. The
[asymmetric tests](../experiments/check_m8_5_filters.py) reject a reversed
sign, a changed endpoint and an extra vanishing factor. They supplement
the general derivation with a fixed-parameter implementation check.

Run from the problem directory in PowerShell with the repository virtual
environment. The runs used Python 3.13.4, SymPy 1.14.0, python-flint 0.9.0,
z3-solver 4.16.0.0 and NumPy 2.5.5. No random sampling or floating tolerances
decide the results. Each replay verifies its saved receipt and source hashes.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
foreach ($job in @('reductions','inverse','selection','filters')) {
    $logs = "experiments/output/m85-" + [guid]::NewGuid().ToString("N")
    & $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B "experiments/check_m8_5_$job.py"
    if ($LASTEXITCODE -ne 0) { throw $job }
}
~~~
