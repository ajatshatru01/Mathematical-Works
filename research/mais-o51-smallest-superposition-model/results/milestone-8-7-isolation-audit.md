# Milestone 8.7 · Complex isolation and a smaller uniform bound

**2026-12-24 · Verified under the stated dependencies.** For every fixed real
$0<S<1$, $I>0$, $\lambda>0$ in the [master theorem](milestone-8-3-master-theorem.md),
the entire minimizing set is finite. There are at most **640 off-axis sign
orbits** and **1,284 physical quadruples**. The earlier bound of 9,184
is valid. Section 5 improves it using the same isolated-root Bézout theorem.
Sharpness is unverified.

The statement includes axis coexistence, ties between off-axis orbits, equal
magnitudes, activation seams and singular winners. Only simultaneous reversal
of both weights is quotiented. The argument concerns one fixed minimum
level. There is no assertion about all losing critical points.

## 1. Physical roots and the polynomial relaxation

Use [attainment and the axis values](milestone-8-4-coverage-audit.md) and
[sign, bias and chart coverage](milestone-8-5-selection-audit.md).
For an off-axis winner the cross coefficient is negative. Choose the first
coordinate to have the common code ++-+ and normally the larger magnitude.
Divide by its importance. Write $w>0,L>0,V$ for the relative second importance,
penalty and minimum, $q=1-S$, $v=q/3-q^2/4$. The axes give $V\le\min(1,w)v$.
Let $t=|w_1w_2|$, $T=1/t$, $a=|w_1/w_2|$ in this feature order. The signals
are $ta,t/a$ and the biases are $t(1-h),t(1-k)$. For the affine case only,
use the reciprocal ratio as $a$.

For normalized signal $x$, set $P=xX-Y+1-h$,
$A=\mathbb E[P_+^2]$, $B=2\mathbb E[XP_+]=A_x$ on each chamber.
The scalar loss times $T^2$ is $qT^2/3-TB+A$. The
[direct integration](../experiments/check_m8_7_equations.py) treats both
atoms and integrates the active uniform slices up to $Y=1-h+xX$ or $1$.
For a common output the split in $X$ is $h/x$. On the mixed chart the
partial slice extends throughout. With subscripts c, m and f for common,
mixed and fully active continuations,

$$
 A_c-A_f=-Sqh^3/3-q^2h^4/(12x),\qquad
 A_m-A_c=q^2(h-x)^4/(12x).
$$

Differentiating in $x$ gives the $B$ differences. Thus the scalar losses
match through second order at $h=0$ and $h=x$ respectively. The third
derivatives need not match. For a fully active output the scaled loss is

$$
 v[(T-x)^2+1]+\big[h-1+q(T+1-x)/2\big]^2 .
$$

Stationarity forces centering even at its interface. Substitution there
preserves the value and first derivatives. The mixed/common knot belongs
to common and the common/affine knot to affine. All derivatives used below
are physical interior derivatives of the matching continuations.

For a non-affine second output put $C=(1+w)q/3-V>q/3$ and evaluate the
two charts at $(a,h),(1/a,k)$. For the affine case evaluate common at
$(1/a,h)$ and put $A_2=v(a^2+1)$, $B_2=2va$, $C=q/3+wv-V>wv$.
Here $C$ denotes a level coefficient, distinct from the disappearance
threshold. The scaled loss difference is
$D=CT^2-T(B_1+wB_2)+A_1+wA_2+2L$. With $E=-A_h+TB_h$ in the relevant
bias variable, every winner satisfies

$$
 E_1=0,\quad E_2=0\ \text{when present},\quad
 P_0=A_1+wA_2+2L-CT^2=0,\quad Q_0=B_1+wB_2-2CT=0. \tag{1}
$$

These follow from $-D_h,-D_k/w,D-TD_T,-D_T$ at a stationary zero.
The affine case omits $k$. We can drop ratio stationarity, chamber inequalities
and reality for an upper bound. No Hessian inverse is used.

## 2. Why checking infinity is enough

Work over $\mathbb C$ with the parameters fixed, clearing powers of $a$
on $a\ne0$. The [original proof](finite-minimizing-fibers.md) uses
constructibility of projection. Here is an elementary justification in this
setting. To eliminate one variable from a conjunction, multiply all
inequations into $G\ne0$. Split by leading coefficients so the degrees
of the equations and $G$ are fixed, including the identically zero cases.
If every equation vanishes identically, any nonzero polynomial $G$ permits
a choice. Otherwise compute the monic gcd $F$ of the nonzero equations
by Euclidean division, branching on vanishing coefficients of remainders.
Each branch uses only nonzero divisors and degrees decrease. A permissible
root exists precisely if $F$ has positive degree and $F$ fails to divide
$G^{\deg F}$, since this power accounts for every multiplicity.
These are finite polynomial conditions after clearing the known denominators.
Distribute finite alternatives and iterate. In one coordinate the resulting
Boolean combination of polynomial zero tests is finite or cofinite.

**Fixed ratio.** At a fixed physical $a>0$, infinitely many possible $T$
would permit $|T|\to\infty$. For either common coordinate,

$$
 E_c=q(x-T)+1+S-2h+Sqh^2+q^2(x+T)h^3/(3x^2).
$$

After division by $T$ the limiting leading coefficient is nonzero, so all
roots stay bounded. In the mixed equation the quadratic coefficient is $q$,
the linear coefficient is $q^2T+O(1)$ and the constant is $O(1+|T|)$.
An unbounded subsequence gives $k/T\to-q$ by division by $Tk$. Then
$B_2/T^2\to q^4/2$, contradicting $Q_0=0$. On a bounded subsequence
both moments stay bounded, again impossible. The affine term is fixed.
For each remaining $T$ the common equation is nonzero even at $T=-x$
because $Sq>0$. The mixed quadratic is nonzero as well. This proves
finiteness over each positive ratio, including $a=1$.

**Varying ratio.** An infinite projection would contain all but finitely
many positive integers. Hence take $a\to+\infty$ with complex solutions.
The following check rules this out without assuming real bias or scale
variables, fixed power laws or simple roots.

## 3. An independent enumeration of possible leading terms

Each equation is a finite Laurent sum in $(a,h,k,T)$, omitting $k$ in the
affine case. The [coefficient record](../certificates/milestone-8-7-equations-v1.json)
lists exponents and coefficients after collecting like terms. The substitution
$S=m/(1+m)$ for $m>0$ gives numerators and denominators with coefficients
of one strict sign in $m,w,L,C$. Thus no listed term disappears anywhere in
the domain.

Pass to a subsequence on which each coordinate is either always zero or
never zero. For nonzero coordinates take logarithms of absolute values.
Temporarily replace a zero coordinate by a positive number whose logarithm
is $-n(1+\sum|\log |z||)$ at step $n$, summing over nonzero coordinates.
Only the ratio has negative powers, and every equation has a nonzero constant
term. Added monomials therefore tend to zero even relative to the largest
surviving term. Pass to a further subsequence on which phases converge
and all pairwise differences of log monomial magnitudes have extended
real limits.

Write $\ell_n$ for the resulting vector of log magnitudes. In each equation
take the leading group of exponents, those within bounded log distance of
the maximum. Every other term falls behind by a distance tending to infinity.
Each group needs at least two terms for cancellation. Let $W$ be the span
of differences of exponents **within** these groups. The projection of
$\ell_n$ onto $W$ is bounded, since its dot products with a basis are bounded.
Write $\ell_n=p_n+r_n$ with $p_n\perp W$ and $r_n$ bounded. After a
subsequence $r_n$ converges. Then $(p_n)_a\to+\infty$. For large $n$ the
weights $p_n/(p_n)_a$ make precisely the leading terms tie for largest
weight in each equation. Dividing each equation by the common leading
factor $\exp(e\cdot p_n)$ for any leading exponent $e$ leaves in the limit
a simultaneous zero of the leading sums. Its amplitudes have moduli
$\exp(\lim r_n)$ and the limiting phases, all nonzero. The ratio amplitude
is positive. Scale it to one by multiplying the amplitudes by powers of
its reciprocal with any one weight vector giving those groups. Every
term in each leading sum receives the same factor.

The [escape checker](../experiments/check_m8_7_escape.py) uses weights
$(1,X,Y,Z)$ and maximizes the dot product against each support. It branches
on smaller, equal and larger at each new monomial. Integer Fourier–Motzkin
elimination compares every lower and upper bound, retaining strictness if
either is strict. One-sided bounds impose no further restriction. Only
feasible branches with at least two leaders per completed equation survive.
A second enumeration in exact linear real arithmetic blocks each entire
pattern of maximal terms until unsatisfiability. Both give the following
nine patterns. Each row gives representative weights. The argument allows arbitrary
growth rates for the original sequence.

| Second code | Representative $(X,Y,Z)$ | Contradiction below |
|---|---|---|
| Common | $(0,-2/3,1)$ and $(1/2,-2/3,1)$ | A |
| Mixed | $(0,0,1)$ and $(1/2,0,1)$ | A |
| Affine | $(-2/3,\text{omitted},1)$ | A |
| Common | $(1,0,-1)$ | B |
| Common | $(4/5,-2/3,6/5)$ | C |
| Mixed | $(4/5,0,6/5)$ | C |
| Mixed | $(1,1,1)$ | D |

## 4. Excluding all nine patterns

Let $H,K,U$ be the nonzero complex amplitudes for $h,k,T$. Denote the
leading sums of (1) by $E,F,P,Q$ in that order. The
[exact leading forms](../certificates/milestone-8-7-escape-v2.json) give
the following contradictions.

**A.** Put $d=q/3$ or, in the affine row, $d=wv$. Here $P=d-CU^2$,
$Q=2d-2CU$. Subtract $UQ/2$ from $P$ to get $d(1-U)=0$. Hence $U=1$
and $C=d$, violating the strict axis comparison.

**B.** $P+HE/4=-SqH^3/12\ne0$. This covers cancellation of the weak
cubic coefficient as $T$ becomes small.

**C.** $P+HE/3-4UQ/3=5CU^2/3\ne0$. This rules out the balance in which
$|T|$ grows faster than $a$.

**D.** Write $B_s=q^2H^4/12$, $B_w=q^2K^2/2$. Here

$$
 Q=B_s+wB_w,\qquad
 3P+HE+wKF=(1+4U)B_s+2UwB_w .
$$

Consequently $(1+2U)B_s=0$, so $U=-1/2$. The strong and mixed bias
equations now give $H=-6S/q$, $K=q/2$. Only at this step do we use
positivity to reject the combined leading coefficient
$108S^4/q^2+wq^4/8$. Complex fourth and second powers could otherwise cancel.

This exhausts escape and agrees with the three limit regimes in the
original argument. The complex ratio projection is finite. Each positive
ratio has finite complex fiber by §2. Choose a neighborhood avoiding
$a=0$, all other projected ratios and the other points of the same fiber.
Every physical solution is therefore isolated **over the complex numbers**
even after denominator clearing. Components elsewhere cause no difficulty.

## 5. Counting the physical configurations

Use the isolated-root form of [affine Bézout](milestone-8-2-theorem-register.md).
For $n$ polynomial equations in $n$ complex variables the number of distinct
isolated complex zeros is at most the product of total degrees, allowing
other components. This is the imported algebraic bound. The systems below
are square with fixed coefficients. We need only distinct roots. Singular
roots contribute at least one each.

For comparison, in the original order $E_1,E_2,Q_0,P_0$ the total degrees
after clearing powers of $a$ are $(4,7,8,7)$ for common and $(4,4,4,6)$ for
mixed, with $(7,7,7)$ for affine after omission. Their products are
$1568,384,343$. Two assignments per chart, two simultaneous signs and at
most four axes give the audited $4+4(1568+384+343)=9184$.

**A smaller bound.** First differentiate as in (1), then substitute
$a=z$, $T=u^2/z$ with $z\ne0$. Use the following remaining changes.
The entries now use equation order $E_1,E_2,P_0,Q_0$, omitting $E_2$ in
the affine chart. Clearing exponents mean the powers of $z$ multiplying
the respective Laurent equations.

| Second code | $(h,k)$ | Clearing exponents | Degrees | Lifts | Roots per assignment |
|---|---|---|---|---:|---:|
| Common | $(y,b/z)$ | 3, 2, 3, 2 | 5, 5, 6, 4 | 2 | 300 |
| Mixed | $(y,b^2/z)$ | 3, 2, 3, 2 | 5, 4, 6, 4 | 4 | 120 |
| Affine | $(y/z,\text{omitted})$ | 2, 3, 2 | 5, 5, 4 | 2 | 50 |

For example, in the mixed case $a^i h^j k^l T^m$ becomes
$z^{i-l-m}y^j b^{2l}u^{2m}$. In common the exponent of $b$ is $l$.
In affine the exponent of $z$ is $i-j-m$. The
[degree checker](../experiments/check_m8_7_count.py) both applies these
rules and reconstructs the transformed polynomials from the conditional
scalar primitives in 8.4. The [receipt](../certificates/milestone-8-7-count-v1.json)
records the degrees, changes of variables and products.

Each physical root has two distinct choices $u=\pm\sqrt{aT}$ since
$aT>0$. In mixed, $0<b_{\rm weak}<t$ implies $k=1-b_{\rm weak}/t>0$,
so $b=\pm\sqrt{ak}$ provides another independent pair. In the other
charts the remaining variables are unique. Different original tuples
have disjoint lifts. All these lifts are isolated because the map is
continuous for $z\ne0$, the original root is isolated, and its inverse
image is finite. Equivalently the Jacobians are $2u/z^2$ or $4bu/z^2$
in mixed, up to ordering. Thus divide the product of the transformed
degrees by the listed number of lifts. The artificial square-root signs
in this step are separate from the physical sign reversal.

When **both outputs are common**, keep the original feature order, even
when the second weight is larger. The common formula applies to each
output in its own chamber. The first signal ratio may be anywhere in
$(0,\infty)$. The equations, $V\le wv$, and the fixed-ratio proof apply
on that entire domain. Thus one system with $w=I,L=\lambda$ covers both
orders. Distinct swapped orbits at $I=1$ remain distinct roots of that
system. Mixed and affine each need the two choices of which feature is
common. For fixed assignment, the physical signals, cross coefficient and
biases are reconstructed uniquely from the root, including the centered
affine bias. This gives

$$
 n\le 300+2(120+50)=640,\qquad
 \#\arg\min J\le 4+2\cdot640=\boxed{1284}.
$$

The bound is valid at every fixed admissible parameter triple. In master
§5 the maximum required off-axis list length may consequently be reduced
from 4,592 to 640. The original statement and its receipts remain intact.

## 6. A singular seam and the scope of verification

The [singular example](singular-interface-winner.md) at $S=4/5$ provides
a test of the distinction between isolation and nonsingularity.
The [replay](../experiments/check_m8_7_seam.py) verified the rational
contraction and rejected a displaced loss. The mixed and common
continuations describe the same orbit at the knot. The positive scale
direction and positive transverse block leave exactly one zero mode
by the stationary Schur complement and the determinant equation.
Along the kernel the two inward cubic bounds are strictly positive.
The vanishing lower coefficients follow from the root equations and
the kernel condition. Interval containment of zero alone would be
insufficient. The [replay record](../certificates/milestone-8-7-seam-v1.json)
matches all 2,829 leaves in six charts and both local interior guards.
There are two physical sign representatives. The local guards exclude
singular minima in the specified neighboring strict interiors only.
No universal classification of singularities follows or is needed.

**Reproducibility.** From the problem directory use Python 3.13.4, SymPy
1.14.0, python-flint 0.9.0 with 256-bit Arb for the seam, NumPy 2.5.5 and
z3-solver 4.16.0.0. The degree and escape checks use exact coefficients.
The finite substitutions in §5 suffice to check the improvement without
repeating any exploratory search. No random inputs or numerical root
tolerances enter certification.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
foreach ($job in @('seam','equations','escape','count')) {
    $logs = "experiments/output/m87-" + [guid]::NewGuid().ToString("N")
    & $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B "experiments/check_m8_7_$job.py"
    if ($LASTEXITCODE -ne 0) { throw $job }
}
~~~

All four saved results replayed. Only **escape v2** is accepted. The
superseded v1 draft let Python evaluate negative powers of the integer
one in floating point. The corrected checker uses symbolic one and
rejects any floating coefficient. The seam comparison normalizes Python
tuple keys to their stored JSON array representation. The projection
and lifting implementation review remains a separate obligation in 8.8.
