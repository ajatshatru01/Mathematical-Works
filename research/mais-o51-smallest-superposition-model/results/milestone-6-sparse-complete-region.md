# Complete unequal rays adjoining sparse participation

**Verified analytic theorem with exact rational bounds; final independent
audit pending.** This closes a two-dimensional normalized parameter region,
including its participation and disappearance joins. It does not cover the
entire normalized domain.

**Extension:** the final section extends the complete classification to
all 0<I<=q at the same q bound. The narrower region below provides the
participation join used by that extension.

## Region and all winners

Put q=1-S. For

    0<q<=2^-60,  0<I<=427*q/1000,

there is a unique participation cutoff Istar(S), with

    4267*q/10000 < Istar(S) < 427*q/1000.

If I<=Istar, exactly the two first-feature axes minimize for every lambda>0:
weights (1,0) and (-1,0), biases (0,mu), and minimum Iv.

If I>Istar, let C>0 be the exactly selected disappearance root below.
For every 0<lambda<C there is exactly one non-axis sign orbit, hence two
configurations. Feature 1 has strictly larger weight magnitude. In original
feature order its chambers are (++-+,++--), with strictly positive biases.
At lambda=C this orbit coexists with the two first-feature axes, giving
exactly four configurations. For lambda>C only those two axes minimize.
There is no internal exchange, activation transition, stationary fold of
the winning branch, or continuous minimizing family in these rays.

The winning interference always satisfies 11/20<t<13/20 below and at C.
In particular disappearance is discontinuous. As I decreases to Istar,
the threshold tends to zero while the non-axis threshold orbit stays away
from the axes. At I=Istar every positive penalty still has only the axes.

## Exact equations and root selection

For the participating part write z=sqrt(q)>0, k=I/q and use

    a=1+z*X, c=t^2/a, b1=z^2*Y, b2=z*H.

The physical weights are (sqrt(a),-t/sqrt(a)) and their simultaneous
reversal. Select the unique real stationary root in

    -4<X<4, -2<Y<2, -1<H<1, 11/20<t<13/20.

The rational objective extension is G=(J-Iv)/q^2, with

    G = -2*t^2*f_k(t) + X^2/3 + Y^2 + k*H^2
        + 2*(lambda/q^2)*t^2 + z*R(X,Y,H,t,k,z),
    f_k(t) = (2*k-1)/6 + t/12 - k*t^2/6.

The exact numerator of R and its positive denominator 12*t*(1+z*X)^3
are stored in `certificates/unequal-sparse-complete-region-v1.json` and
generated directly from the chamber loss by
`experiments/check_unequal_sparse_complete_region.py`. The four equations
are the numerators of G_X=G_Y=G_H=G_t=0, together with the stated open
root box. Their unique root exists for 0<lambda<=C, is physically feasible,
and gives every non-axis global winner. The minimum is Iv+q^2*G at that
root below C, and Iv at and above C. These equations are a uniquely
certified root rule, not an instruction to compare unknown stationary values.

To select C and Istar, use the already established rational quotient
P=(Iv-F1-I*F2)/(2*t^2*q^2) of `solver/sparse_threshold_chart.py` in
coordinates x=X/t, y=Y/t, h=H/t, t. At I>Istar select its unique stationary
root with |x|<5, |y|<3, |h|<1 and 11/20<t<13/20; then C=q^2*P.
The cutoff is the unique physical root of

    P_x=P_y=P_h=P_t=P=0,
    4267/10000<k<427/1000,

in that same shape window, and Istar=q*k. Denominators are positive;
use their cleared numerator equations. Existence and uniqueness of this
five-equation selection are proved below. All endpoints of the displayed
parameter region are included except q=0 and I=0, which are inadmissible.

## Uniform global localization for all positive penalties

Dependencies are the sign/bias and scalar estimates in
`milestone-5-unequal-participation.md` and the uniform sparse estimates in
`milestone-5-finite-threshold.md`. For k in [2/5,1], z<=2^-30, those
estimates apply to every competitive positive-penalty global winner:

    lambda/q^2 <= f_k(t)+500*z,
    |a-1|<5*z*t, a,c,t bounded, b_i<=q/(2*S^2).

For t>=1 use the original definition
f_k(t)=k*(2-t^2)/6-m(t)/(2*t^2), not its cubic-side formula. Its derivative
is negative when k>1/4. On t<=1 the formula displayed above is concave,
with maximum at 1/(4k). The new rational certificate proves that this
maximum lies between 11/20 and 13/20 throughout the k strip, and that

    f_(427/1000)(11/20)+500*2^-30 < 0,
    f_(427/1000)(13/20)+500*2^-30 < 0.

Since the expression increases with k for t<=1, and decreases with t
above one, every positive-penalty winner is strictly inside that t interval.
This uses only lambda>0, so covers the full subthreshold ray rather than
just a neighborhood of disappearance. The same estimate at k=4267/10000
uses max f_k+500*2^-30<0 and excludes participation entirely there.
Monotonicity in importance excludes it at all smaller k as well.

At k=427/1000 the feasible zero-bias trial at t=1/(4k), a=1, c=t^2
has quotient/q^2 at least max f_k-37908*z>0. This proves participation
at the upper endpoint. The participation theorem consequently locates
the true cutoff strictly inside the claimed k interval.

The inherited nuisance bounds give |x|<5, |y|<3, |h|<1 after localization.
Thus |X|<5*(13/20)<4, |Y|<3*(13/20)<2 and |H|<13/20<1.
The certificate separately checks a>t, b1<t and c+b2<t from
|a-1|<15*z and b_i<=q/(2*S^2). These force the two stated chambers with
strict margins and feature 1 stronger. All other orientations and
chambers are excluded by these global bounds, without a numerical search.

## Full stationary uniqueness

The change from (x,y,h) to (X,Y,H) is essential: the limiting objective
has no mixed Hessian entries in the new coordinates. Its three nuisance
curvatures are 2/3, 2 and 2k. At lambda=0 the t curvature is

    4*k*t^2 - t - 4*(2*k-1)/6.

Its t derivative 8*k*t-1 is positive on the entire box. An exact endpoint
bound makes every limiting curvature greater than 1/20. Positive lambda
only increases the t curvature by 4*lambda/q^2.

The checker bounds every Hessian entry of R by summing absolute polynomial
coefficients over the full box, using 1+zX>=99/100 and t>=11/20 to bound
the denominator and its logarithmic derivatives. Four times z times this
entry bound is strictly smaller than the limiting minimum curvature.
Hence the full Hessian of G is positive definite throughout the convex
box for every lambda>=0. There can be at most one stationary root there.
Global attainment and the exhaustive localization supply that root below
disappearance. The implicit function theorem gives analytic continuation
in lambda with no fold. Strict chamber margins rule out activation changes;
unique global stationarity rules out orbit exchanges and continuous families.

The same original-chart error bound 37908*z preserves strict concavity of
P in its enlarged sparse box, since 4*37908*z<k/3. The threshold co-winner
therefore selects the unique stationary quotient root.

## Boundary joins and duality

For fixed participating S,I, take positive penalties approaching C from
below. Uniform competitive compactness and t>11/20 give a finite non-axis
co-winner at C. Its stationary root is unique by strict convexity. The
axes also minimize there, and strictly increasing penalty excludes every
non-axis point above C. This proves the stated multiplicities.

As importance decreases to the cutoff, C tends to zero by the established
continuity in importance. The same localization bounds hold uniformly,
so a finite zero-quotient root persists. The zero-threshold sign and bias
theorem applies to it. Strict concavity of P identifies it uniquely at
fixed k. No k below the cutoff can have a finite zero quotient: its
positive strong loss would yield strict improvement at an intermediate
importance. No k above the cutoff can have a stationary zero quotient in
this box, because the unique stationary quotient root has positive value.
Thus the five-equation cutoff root selection is unique.

At this root the importance derivative of the optimized quotient is
(v-F2)/(2*t^2*q)>0, since F1=I*(v-F2)>0. Nonsingular quotient Hessian
and this derivative give a local analytic cutoff curve and a transverse
join of the positive threshold to zero. The parameter bounds q=2^-60
and k=427/1000 are limits of the present certificate, not claimed physical
transition curves.

For I>1 apply the theorem when 1/I<=427*(1-S)/1000. Solve the normalized
problem at importance 1/I and penalty lambda/I. Swap the two features
in both weights and biases, multiply the minimum loss by I, and multiply
the normalized disappearance penalty by I. Multiplicities are preserved;
the stronger feature becomes original feature 2.

## Certificate and limits

Run the repository Python with `-X int_max_str_digits=0` and
`experiments/check_unequal_sparse_complete_region.py --report <fresh-path>`.
The checker rejects reversed localization and negative-curvature false
claims. Replay `experiments/check_unequal_sparse_window.py` for the inherited
37908 value/Hessian perturbation bound. The exact objective identity is
checked symbolically after the coordinate transformation.

Still open: exhaustive coverage outside this sparse region and the other
certified regions, global classification of all internal surfaces, and
the remaining joins away from these neighborhoods. This regional theorem
does not declare Milestone 6 complete.

## Extension to all 0<I<=q

**Verified by `certificates/unequal-sparse-all-rays-v1.json`.** The same
complete phase pattern and counts hold throughout

    0<q<=2^-60, 0<I<=q.

The cutoff remains the root already selected above. Below or at the cutoff
all positive penalties have two axes. Above it there is one first-feature-
strong mixed-chamber sign orbit below C, four configurations at C, and
two axes above C. There is no internal transition. The interference bound
for this enlarged region is 1/5<t<99/100, rather than the narrower bound
of the preceding theorem. This proves an entire region of full rays, not
merely a threshold neighborhood or a finite sample of importances.

### Localization without assuming a phase pattern

It suffices to consider k in [4267/10000,1], because the earlier axis
exclusion applies to all smaller importances. The limiting quotient has
its unique maximum at 1/(4k), inside (1/5,7/10). Outside that interval
its gap from the maximum is at least (2/5)*(1/20)^2/6. This follows from
the completed square on t<=1 and monotonicity above one. The certificate
checks that this gap exceeds (500+37908)*2^-30. Comparing the global
upper bound lambda/q^2<=f_k(t)+500*z against the feasible zero-bias
threshold trial forces every near-threshold winner into (1/5,7/10).

Competitive compactness gives a finite non-axis threshold co-winner in
that interval. The general two-penalty comparison implies that every
earlier global winner has interference at least that co-winner's. Thus
t>1/5 on the entire subthreshold ray. This reasoning does not assume
threshold-orbit uniqueness; uniqueness is proved subsequently.

For an upper bound, define the limiting reconstruction excess

    g0(k,t)=m(t)+k*(t^4-2*t^2)/3,
    m(t)=t^2/3-t^3/6 for t<=1,
         1/3-1/(6*t) for t>=1.

The inherited all-winner scalar estimates and t<3 imply

    (J-Iv)/q^2 >= g0(k,t)+2*(lambda/q^2)*t^2-3600*z.

Indeed the strong error bound contributes 6*z*t^2; the weak improvement
bound contributes at most (380*z+3*q)*k*t^2. With k<=1, z<=1 and
t<3, their sum is bounded by 3600*z. The weak estimate is valid on both
c<=1 and c>1, using the scalar and single-event bounds respectively.

For every k in the stated interval, g0 is strictly increasing for t>=.99.
On [.99,1] check g0'/t at t=.99,k=1 and its positive t derivative;
above one, g0'=1/(6*t^2)+4*k*t*(t^2-1)/3>0. The gap
g0(k,.99)-g0(k,.9) is smallest at k=1 and is strictly positive there.
The feasible zero-bias trial a=1,t=.9 has reconstruction excess at most
g0(k,.9)+2*(.9)^2*z*Bvalue, where Bvalue is the certified uniform
quotient remainder bound on the enlarged shape box. The certificate
checks that this gap exceeds (3600+2*(.9)^2*Bvalue)*z. The trial also
has smaller penalty than every t>=.99 configuration. Hence no such
configuration is a global winner at any positive penalty.

The nuisance and corner bounds now place every winner strictly inside
|x|<5, |y|<3, |h|<1, 1/5<t<99/100, with chambers (++-+,++--) and
feature 1 stronger. The checker verifies all strict corner margins on
this enlarged interval. It derives the remainder directly from the
original chamber objective, not from a fitted approximation.

### Concave quotient implies a unique full-ray winner

Here is the analytical reduction used for the enlarged region. On a
convex product box U times a positive t interval, suppose the quotient
P(u,t) has a uniformly negative-definite full Hessian. Let

    p(t)=max_{u in U} P(u,t).

Strict concavity gives a unique nuisance maximizer. The function p is
strictly concave: interpolate the two maximizers and use the strict
joint concavity inequality. At any interior nuisance stationary root
p is smooth, with p''<0 by the Hessian Schur complement.

At a physical non-axis global winner, nuisance stationarity gives
P_u=0, so P=p. Write Lambda=lambda/q^2. The reduced axis excess is
g(t)=2*t^2*(Lambda-p(t)). Its stationarity and competitiveness imply

    Lambda=p(t)+(t/2)*p'(t),  p(t)>=Lambda,  p'(t)<=0.

The last two inequalities are strict below disappearance. There cannot
be two such stationary interferences t1<t2 for the same Lambda.
Strict concavity gives p(t2)<p(t1) when p'(t1)<=0 and also
p'(t2)<p'(t1). Therefore
p(t2)+(t2/2)*p'(t2)<p(t1)+(t1/2)*p'(t1), a contradiction.
Only differentiability at the two stationary points is needed; nuisance
maximizers on the box boundary elsewhere cause no gap in the argument.

The certificate bounds every entry of the full quotient Hessian remainder
on the enlarged box. Four times z times that bound is smaller than
k/3, the smallest absolute limiting curvature. Thus P is strictly
concave throughout this box. Global existence and the preceding exhaustive
localization now give exactly one winning root at every subthreshold
penalty, and exactly one finite non-axis root at disappearance.

At the winning root the reduced second derivative is

    g''=-6*t*p'-2*t^2*p''>0.

The nuisance Hessian of G is positive definite as well, so the full
stationary Jacobian is nonsingular, including at disappearance where
p'=0. This proves analytic continuation of the winning branch and excludes
penalty folds. Strict corner inequalities and uniqueness exclude all
internal activation or orbit exchanges.

### Expanded exact root rule and original configurations

For I>Istar, use the numerators of

    P_x=P_y=P_h=0,
    2*(lambda/q^2-P)-t*P_t=0,

with |x|<5, |y|<3, |h|<1, 1/5<t<99/100 and P>=lambda/q^2.
Include the physical mixed-chamber inequalities and positive biases.
There is exactly one root for 0<lambda<=C; above C there is none.
This uniqueness statement is justified by the concavity argument, rather
than an unresolved comparison between stationary candidates.

Recover a=1+t*z*x, c=t^2/a, b1=t*q*y, b2=t*z*h, and weights
(sqrt(a),-t/sqrt(a)) plus simultaneous reversal. The minimum below C is
Iv+2*t^2*q^2*(lambda/q^2-P). At C add the two axes; above it select
the axes alone. Select C by the unique four-equation stationary quotient
root, as before. All polynomials and positive denominators are supplied
by `solver/sparse_threshold_chart.py`.

The participation join proved earlier remains valid. Feature-swap duality
now also covers I>1 with 1/I<=q, scaling penalty and minimum loss as stated
above and restoring the stronger feature as original feature 2.

Replay `experiments/check_unequal_sparse_all_rays.py --report <fresh-path>`.
It checks the new global localization margins, enlarged quotient Hessian,
chamber bounds and false-claim controls, and hash-checks the participation
certificate. The earlier 37908 perturbation bound remains an explicitly
replayed dependency for the near-threshold localization step.
