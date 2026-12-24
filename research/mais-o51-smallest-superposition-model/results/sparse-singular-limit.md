# A uniform sparse exclusion for both strict interiors

## Statement and conventions

**Verified analytic result, independent final review pending.** There exists
an absolute ε>0 such that for every 0<q=1-S<ε, every positive importance
ratio and every positive penalty, no global winner of unequal nonzero
magnitudes has singular Hessian in strict common/common or strict
mixed-weak. See sparse-singular-cutoff.md for an explicit conservative
ε. The intermediate strips above the numerical bands remain open.

Use the sign and bias results, scalar loss bounds and ratio estimates in
ordinary-interior-comparison.md and milestone-4-sparse-tail-curve.md.
Order the squared signals a>c, divide by the importance of a and put
w>0 for the other importance, t=√(ac), d=t/a, S=1-q. Divide the loss
again by q. The penalty is now 2L t² with L>0. Write f(x,b,t) for one
output's reconstruction term after division by q. Its physical bias is b.
The strong output uses the common formula. All derivatives are local to
the indicated open chambers, including when taking one-sided limits.

Suppose there is a sequence of singular winners with q tending to zero.
Pass to convergent subsequences as needed. The two axis comparisons give
an upper bound min(1,w)v/q where v=q/3-q²/4. For x≤1 the scalar lower
bound is (1-x)²v/q, by conditioning on interference. Consequently
a≥1-1/√2. The bias equation equates expected prediction with the
active target expectation, at most q/2. The event of zero interfering
input gives a≤1/S and the double atom gives b≤q/(2S²) for both biases.

For direct verification the two formulas are

    f = S[(1-x)²/3+(x-1)b+b²/q+b³/(3t)] + q[1/3+P-P_x],
    P = [(x+b)^4-b^4-H]/(12xt),

with H=0 in mixed and H=(x+b-t)^4 in common. Differentiate holding b,t
fixed. The common formula also equals

    (1/3-q/4)[(1-x)²+t²]+[b-q(1-x+t)/2]²/q
       - S(t-b)³/(3t) - q(1+x)(t-b)^4/(12x²t).

These identities follow by integrating the two uniform inputs, or by
the exact chamber check below. Interior coordinate changes are invertible.
Whenever a positive transverse Hessian is eliminated by stationarity,
the remaining one-dimensional profile must have second and third
derivatives zero at a singular minimum, and fourth derivative nonnegative.
This follows by the Schur complement and the two-sided Taylor test.

## Ratios with positive limit

Here a,c,t stay bounded away from zero. Substitute b=qB. Dividing the
B equation by q gives limiting equation 2B+x-1=0. The profiled scalar
term is analytic on either chamber continuation, with expansion

    (1-x)²/3 + q g(x,t) + O(q²).

The coefficient g is obtained by setting B=(1-x)/2 before expanding.
All fixed-order derivatives of the remainder obey the same bound on
compact sets by the implicit function theorem. There are only two
continuations, so a subsequence can use a single pair throughout.

First suppose w has finite positive limit. The leading objective is
[(1-a)²+w(1-c)²]/3+2Lac. Stationarity bounds L. A zero determinant
forces 3L→√w in the limiting equations. Compatibility of the two
gradient equations then gives w→1, L→1/3 and a+c→1.
Use k=a+c and z=c/k. Eliminate k by its positive leading curvature
2/3. Put m=w-1 and n=L-1/3. Up to a constant the profile is

    m(1-z)²/3 + 2n z(1-z) + q G(z) + O((|m|+|n|+q)²),

where G is the sum of the two g terms at k=1. The first two derivatives
of the two displayed quadratic coefficients form an invertible matrix
with determinant 4/3. Thus stationarity and singularity imply m,n=O(q).
The third and fourth derivative tests require G'''=0 and G''''≥0
at the limit. For mixed-weak, with z=d²/(1+d²),

    G''' = -(1+d²)^4(15d²+1)/(32d³) < 0.

For common/common the weak inequality t-c<b implies d→1. The common
continuation gives G''''(1/2)=-38. Both cases contradict minimality.

If w tends to zero or infinity, divide instead by the larger importance
and call the smaller relative importance η→0. Denote the more important
signal by X and the other by Y. The penalty coefficient in this
normalization is O(η+q) by Y stationarity. X tends to one by the axis
bound. If η/q is unbounded, along a subsequence with η/q→∞ the Hessian
has diagonals 2/3+O(q), 2η/3+O(q) and cross term O(η+q), hence is
positive definite. Otherwise η=O(q). Eliminate X by its positive curvature.
The profile up to a constant is

    η(1-Y)²/3 + 2 L_normalized Y + q g(1,√Y) + O(q²).

At Y→1 both continuations give derivative 1/12 for g(1,√Y), so
stationarity fails by nonnegative penalty. Otherwise the more important
signal must be the larger, and g(1,√Y)=Y/3-Y^(3/2)/6. Its third
derivative is 1/(16Y^(3/2)), contradicting the cubic test.

## Ratios tending to zero

Now c=t²/a→0. The weak scalar bound gives w≤(1-c)^(-2)=1+O(t²).
The strong loss is at most w(2c-c²)v/q, so a→1 by the scalar bound
and a≤1/S. The ratio bounds in ordinary-interior-comparison.md imply
r=q/t is bounded. Moreover w≥Cq for some absolute C>0. Indeed on
double-uniform inputs with target in [1/2,1] the strong output is
active for all interfering inputs when t is small. Integrating the
squared residual over the latter input gives at least t²/12 by
variance, so the strong term is at least qt²/24.

### Common/common near the axis

Write u=t-b_w. Here 0<u<c. Hence q and t are comparable by the bias
bound and bounded r. Work with t as the profile coordinate and
(a,b_s,b_w) transverse. The weak correction to the fully active
formula is -S u³/(3t)-D u⁴ with D=q(1+c)/(12c²t)=O(t^-4).
For partial derivatives at fixed a,b_w, each t derivative of D costs
at most one inverse power of t. Differentiating in a costs none.
The weak bias curvature is 2/q+O(1), its mixed derivatives with a,t
are respectively O(t²), O(1), and its aa,at entries are O(t²), O(t).
For example the correction's largest bias curvature is O(Du²)=O(1).
Here and below these scalar estimates precede multiplication by w.

For the strong output, b_s=O(q) and the common formula give
f_a=2(a-1)/3+O(q), f_aa=2/3+O(q), f_ab=O(1), f_bb=2/q+O(1),
f_at=O(q) and eventually f_bt=O(q). To see the last two bounds, expand P after
subtracting (a+b-t)^4. The only remaining inverse-t terms in f are
multiples of b³/t and q b⁴/t with smooth a coefficients. In the
bias equation the b³/t term has mixed derivative O(b²/t²), initially
only O(1). First use a stationarity to get a-1=O(t), then the strong
bias equation 2S b_s/q=O(|1-a|+q+b_s²/t) gives b_s=O(t²).
The stated f_bt estimate applies after this improvement.

The transverse bias block is positive and its a Schur complement tends
to 2/3. Differentiating transverse stationarity therefore gives
a'=O(t), b_s'=O(t²), b_w'=O(t). For the weak row the factor w cancels.
The profile cubic equals the third directional derivative along this
tangent with its velocity frozen, since differentiated transverse
stationarity cancels the acceleration terms. The penalty contributes
zero. The strong cubic is O(t) by the expansion just given. The weak
fully active cubic is O(1) since along the frozen tangent c'=O(t),
c''=O(1), c'''=O(t) and the bias-square term is explicit.
For the two subtracted terms the cubic is

    -2S(1+O(t))/t - 24 D u (1+O(t)).

Indeed u'=1+O(t) and u''=0 on the straight tangent. Each derivative
on a coefficient instead of u adds a relative O(u/t)=O(t).
The result is strictly negative after weighting and summing, since
w≥Cq and q is comparable to t. This also handles u/c tending to zero.

### Mixed-weak near the axis

Profile at fixed t over a and the two biases. Denote the profiled
reconstruction by H(t,r,w) with r=q/t. Use b_i=qB_i, c=t²/a.
The two scalar bias equations divided by q in B coordinates (and by
their respective importances) and the a equation are analytic at t=0
for bounded r. In fact the mixed P has a removable x denominator
after expanding the numerator. Its remaining denominator t cancels
against q or the displayed signal or bias factors. In the strong
formula the only inverse-t terms have at least three bias powers.
At t=0 the equations reduce to

    2B_s+a-1=0,   2B_w-1=0,   2(a-1)/3=0.

Their Jacobian is invertible. Bounded biases and a→1 force convergence
to this solution. The transverse Hessian is positive for small t,
since after the two positive bias pivots the a curvature tends to 2/3.
All assertions are uniform near each subsequential limit of r,w,
including zero, by analytic continuation of the divided equations.

Define E=t∂t-r∂r, the logarithmic derivative at fixed q. At a singular
winner both P2=E(E-2)H and P3=(E-1)P2 vanish. Indeed the penalty is
annihilated, and these are t²H''-tH' and t³H''' at fixed q.
Set

    U=w(1-w)t⁴/3,    V=(w/4-1/6)t⁴r,
    W=w t³r²/3,      Z=w t²r³/12.

Then

    P2 = 8U+3V+W-3Z + R2,
    P3 = 24U+6V+6Z + R3,
    Ri = O(w t³r³ + t⁴r² + t⁵r + w|1-w|t⁶).

Here are details of the error estimate. Substitute the trial transverse
values a0=1-wt², c0=t²/a0, B_s=0, B_w=(1-c0)/2. Applying the two
operators to the resulting rational function through t degree four
gives exactly the displayed terms with residuals -w t⁴r³/4 and 0.
The checker expands in t with r held symbolic before applying E.
For the correction from the trial to the stationary profile, the
residuals of the divided scalar bias equations and the a equation are

    O(t²),   O(t²r+tr²),   O(wt⁴+t²r)

respectively. In the strong bias row at zero bias the continuous
interference contribution is O(qt) since a0-1=O(t²). In the weak
row the terms beyond 2S B_w+S(c0-1) come from b_w²/t and q times
the mixed moment derivative, of order O(tr²+t²r). In the a row the
leading residual is O(wt⁴) by the choice of a0, and the continuous
strong contribution is O(qt). These bounds follow also by direct
substitution in f. First solve the bias rows at fixed a0, costing
O(qt⁴+wq(t²r+tr²)²) in value by Taylor's formula. Their effect
on the a row is O(qt²+wqt²(t²r+tr²)), since the weak signal has
a derivative O(t²) and the mixed signal-bias derivative is bounded.
Solving the remaining a row costs O((wt⁴+t²r)²). These are analytic
remainders with the indicated monomial factors, by the integral
Taylor formula and the nonzero divided pivots. Thus E preserves the
orders. In particular all terms depending on r in the correction
are bounded by the first three error terms above. For the r-independent
part use the exact profiled function at q=0. It is analytic in t²,w,
is constant in t at w=0, and at w=1 equals (1-2t²)/3 since a+c=1
solves the transverse equation. The remainder after the displayed
t⁴ term in each operator therefore has factors w(1-w)t⁶.
This proves the uniform estimate without dividing by w or 1-w.

If r stays away from zero, Z dominates the other terms by w≥Cq,
so P3 cannot vanish. Hence r→0. Now W=o(Z+t⁴r) by taking the
geometric mean of Z and t⁴r, and both errors are o(M) for
M=|U|+t⁴r+Z. The two equations imply

    Z=V/5+o(M),   U=-3V/10+o(M).

Thus M=O(t⁴r). Any limit of w must be zero or one by the bound on
U. Zero is impossible since Z≥0 and then V/(t⁴r) tends to -1/6.
For w→1 the first equality gives r/t→1/√5 and the second gives
(w-1)/r→3/40, contradicting w≤1+O(t²).

This exhausts subsequential limits and proves the asserted uniform
existence of ε. No claim is made about the location of its largest
possible value or about singularity on a seam.

## Verification

Run audit_sparse_singular_limit.run() from experiments to replay the
identities without overwriting the certificate. The script reconstructs
the loss from chamber_moment, checks both common representations,
the fixed-ratio derivatives, the mixed expansion, and four false
formulas. The result is certificates/sparse-singular-limit-v1.json.
The successful instrumented run is experiments/output/sparse-limit-audit2.
The first run rejected an incorrect constant corner limit. With
x=t², b=t-k t², q=2t the corrected scaled partial is -4k.
This is why the proof retains the cubic from the single-interference
event even when k tends to zero. The script checks algebraic identities.
The compactness, implicit-function and uniform remainder arguments are
analytic and are not a machine-checked proof.

The separate audit_sparse_transverse.run() uses chamber_loss directly
and checks the three transverse equations at t=0, their Jacobian
determinant 8/3, the stated monomial bounds on trial residuals, both
operator residuals after removing their r-independent terms and the
exact w=1 identity. It rejects a false O(t³) strong bias order.
See certificates/sparse-transverse-orders-v1.json and the
sparse-orders-1 log. Neither symbolic computation takes a numerical
limit along a sampled set of parameter values.
