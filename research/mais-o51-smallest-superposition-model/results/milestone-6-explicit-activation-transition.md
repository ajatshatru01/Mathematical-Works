# Explicit unequal-importance global activation transition

**Whole-ray completion, 2026-12-05.** The certificate
`certificates/unequal-low-complete-ray-v6.json` now closes the interval
from zero to the left endpoint of the activation band, with 56 contiguous
penalty panels and 24,967 global exclusion leaves. Combined with the
hash-checked exchange, activation-band, upper-ray and disappearance
certificates below, it classifies every positive penalty at S=3/10,
I=99999/100000. The final independent audit remains pending.

The exact sequence is a first-feature-strong common-chamber orbit;
two distinct common-chamber orbits at the exchange T; the second common
orbit until activation L; the affine-weak orbit until continuous
disappearance C; and the first-feature axes at and above C. The chambers
are (++-+,++-+) before L and (++-+,++++) after L. At L the two chamber
descriptions represent the same physical orbit. Counts including sign
reversal are two everywhere except four at T. There are no additional
ties or internal changes on this ray. The exact isolated roots order
0<T<L<C, with T near .000604922947263232847, L near
.00207324988540673949 and C near .012602330185764635.

Each panel proves uniform stationary existence, positive reduced Hessian,
physical feasibility, improvement over the axes, and exclusion of all
other candidates in all six oriented chamber charts. Adjacent panels
identify their branches by exact endpoint contractions. In the two-root
exchange neighborhood strict interference separation orders their values;
the isolated tie lies inside that neighborhood. Away from it only one
orbit survives global exclusion. This supplies coverage rather than
sampled numerical comparisons.

For reproduction use `experiments/check_unequal_low_complete_ray_fast.py`
with `--input certificates/unequal-low-complete-ray-v6.json`, a fresh
`--checkpoint` and a fresh `--report`, and Python option
`-X int_max_str_digits=0`. This path checks every stored panel, including
the prefix inherited from earlier checkers. The completed generation run
preserves that prefix's provenance. Its exact polynomial transformation
was compared coefficient by coefficient against the reference, and one
shared full panel matched exactly; these checks do not replace the final
independent audit. Weights, biases and losses use the reconstruction rules
below and the selected positive scale rho=B/T in each retained chart.

**Verified, exact computer-assisted local theorem.** Fix S=3/10 and
I=99999/100000. There is a penalty L near 0.00207324988540673949 at which the
unique global sign orbit crosses an activation interface. The exact L is
selected by the three polynomial equations and rational isolating box in
`certificates/unequal-activation-transition-v2.json`. Its box radius is
10^-40 in each of (d,f,lambda); the decimal above is only a reading aid.

The complete rational penalty band in `unequal-activation-band-v2.json`,
of width 2*10^-10, is positive and strictly below disappearance. It contains
(L-gamma,L+gamma) with gamma=10^-10-10^-40. Throughout this band feature
1 has the larger weight magnitude, both biases are positive, and there are
exactly two global configurations, related by simultaneous sign reversal.
The strong output is in ++-+. The weak output is in ++-+ below L and ++++
above L. At L its corner b2-|w1*w2| is zero; assigning zero to plus gives
++++. The two chamber descriptions coincide at this point and must not be
counted as two different configurations. This is a chamber crossing along
one winning orbit, not an orbit exchange.

This certificate covers a local neighborhood of L. It does not yet classify
every positive penalty on this ray or order all of its possible transitions.

## Equations, recovery and exact objective

Use squared signals a=rho, c=rho*d^2, negative interference -rho*d, and
biases b1=rho*d*f, b2=rho*d*(1-d+d*g) in the common chamber. The six
oriented charts are those of the established anchor ray. Each has objective

    K-2*rho*B+rho^2*T,    T=A+2*lambda*d^2.

The unique positive optimal scale is rho=B/T and the reduced loss is
F=K-B^2/T. Define E_x=2*B_x*T-B*T_x for x=d,f,g. At the weak interface g=1,
the certificate solves E_d=E_f=E_g=0 as three polynomials in d,f,lambda.
Every denominator removed in forming these polynomials is positive on the
physical chart. The retained root has 0<d,f<1 and B,T>0.

For each sign sigma=+1,-1 recover

    w1=sigma*sqrt(rho), w2=-sigma*d*sqrt(rho),
    b1=rho*d*f, b2=rho*d.

The minimum loss at L is exactly K-B^2/T at the selected root. On the nearby
common branch use the same stationary equations with g variable. On the
affine-weak branch use the two stationary equations for d,f, its centered
weak bias b2=mu*(1-rho*d^2+rho*d), and that chart's own K,T,B. The global
comparisons below select these roots uniquely in the stored boxes.

## Existence and global optimality

The numerical generator proposes a rational center with 50 decimal places.
It has no proof authority. Let P be the three-equation vector and W the
exact inverse of its Jacobian at this center. For the cube of radius r=10^-40,
the checker bounds each derivative of P using absolute coefficients on
|all coordinates|<=2. Since W*DP(center)=Id exactly, second-derivative
bounds give a contraction estimate for x-W*P(x). Each row satisfies

    |(W P(center))_i|/r + r*sum_k |W_ik|*sum_jl sup|P_k,jl| < 1.

This is a strict self-map and contraction of the closed cube, proving one
and only one root there. A deliberately displaced purported root is rejected.
The root's scale is positive and its exact loss is strictly below Iv; these
are rational polynomial interval inequalities, not overlapping numerical
loss approximations.

All competitive squared signals are below 25 by the scalar lower bound,
since 3v/q<(24/26)^2. If d<1/100, then c<1/400. The weaker signal's scalar
loss gives J>=Iv-2vc>=Iv-2v/400 for either feature orientation. A fixed
feasible interface trial has reduced loss strictly below this bound over the
entire stored penalty band. Thus small d is excluded uniformly.

For 1/100<=d<=1 use the six exhaustive oriented charts, including all
activation faces. Bernstein disjunctions exclude any point with loss above
the same trial or a nonzero necessary stationary equation. Both competing
feature orientations and every other chamber are included. Exactly 269
leaves localize all possible winners to the feature-1-strong common and
affine-weak boxes. The latter has no free physical weak-bias coordinate:
its bias is uniquely centered; its dummy g coordinate is not a continuum
of physical configurations.

For each retained chart the checker bounds a congruence of the reduced
Hessian over the full root box and penalty band. Its positive diagonal
lower bounds a_i and absolute off-diagonal upper bounds c_ij obey
4*c_ij^2<a_i*a_j. This proves strict convexity (in three shape variables for
the common chart and two for the affine-weak chart). At L the two stationary
descriptions coincide. In particular, with

    Wbias = mu*(T-B*d^2+B*d)-B*d,

the exact seam identity is E_g=2*I*d^2*Wbias at g=1. Hence E_g=0 says that
the affine-centered weak bias is precisely rho*d. The piecewise formulas
and their first two derivatives agree on this physical seam, as established
in the equal-importance chamber analysis; the identity is independent of
equal feature importance. Thus both descriptions are the same physical
stationary point. Strict convexity and exhaustion prove it is the unique
global sign orbit.

## Crossing, rather than tangency

Let J be the three-by-three shape Jacobian of E=(E_d,E_f,E_g) in the common
extension, and replace its third column by -partial_lambda E to obtain Jg.
Implicit differentiation gives g'(lambda)=det(Jg)/det(J). The certificate
proves det(Jg)*det(J)>0 throughout the tiny root box. Hence g'>0 at L.
Since b2-rho*d=rho*d^2*(g-1), the weak corner crosses from negative to
positive as penalty increases.

The full physical Hessian is positive definite: the scale has curvature
2T>0 and the certified reduced Hessian is its Schur complement. On the
affine side add the strictly positive centered weak-bias curvature. Matching
second derivatives give a continuously differentiable stationary equation
across the seam. The implicit function theorem and compactness of nearby
global winners therefore give one continued winning branch, with the stated
chambers and multiplicities. No new orbit, tie, or continuous family occurs
at this particular transition.

## Replay and limits

Use the repository virtual environment with
`experiments/check_unequal_activation_transition.py --input
certificates/unequal-activation-transition-v2.json --report <fresh-path>`
from the problem directory. The report includes the complete rational proof
inputs, polynomial equations, software versions and checker hashes. Its
false-axis-optimum test also exercises the actual global positivity checker.
The generating numerical solve is unnecessary for replay.

The band extension uses a uniform parameter contraction, with exact
Bernstein bounds on the preconditioned Jacobian and on its lambda forcing.
Both continued stationary branches exist throughout the entire stored
penalty band. A Neumann-series bound proves g'(lambda)>0 there on the
common extension. The affine branch's weak corner can vanish only when it
also solves the common interface equations, which happens uniquely at L.
Matching derivatives at L fixes its sign. This certifies the physical
branch and counts throughout the stated band. An oversized false parameter
band is rejected by the uniform contraction checker.

Still open for this ray: the winner sequence below the left endpoint of
the certified activation neighborhood. The entire interval from that
neighborhood through disappearance is now classified below.
Independent whole-ray selector comparison remains a Milestone 7 audit.

## Exact affine-weak continuation toward the axis

**Verified in the stated ratio window, not a global-exhaustion claim.**
`certificates/unequal-affine-continuation-v1.json` gives the exact polynomial
E(d,f) on 0<=d<=11/20, 0<=f<=1 for this fixed S,I. The boundary signs in f
are opposite and every zero has E_f>0. Hence each d has exactly one root
0<f(d)<1; these roots form one analytic curve. Write rho=N/D for the scale
obtained from the strong bias equation. Both N,D are positive over the
whole window. This bias scale relation is independent of importance,
because multiplying one feature's loss by a positive weight does not
change its bias stationarity equation.

The ratio equation, after eliminating scale and penalty, gives E=0.
Exact polynomial identities define V with lambda(d)=V/(2N) on this curve;
they remove only the positive factors d and q when d>0. Conditional
Bernstein tests prove lambda'(d)<0 and t'(d)>0, where t=d*N/D. The centered
weak bias is feasible exactly when

    W=q*(D+N*(d-d^2))/2-d*N >= 0.

On E=0, W is positive at d=0, negative at d=11/20, and every zero crosses
with negative derivative. Thus there is exactly one interface ratio, the
one selected by the preceding activation certificate. The affine part is
precisely 0<=d<=d_interface in this window. These checks close in 24 leaves
and reject the reversed sign of the actual bias-root derivative.

At d=0, N/D=1 and the configuration tends to the first-feature axis.
Define lambda_loc by the unique 0<f<1 root E(0,f)=0 and
lambda_loc=V(0,f)/(2N(0,f)). Strict monotonicity gives
lambda_loc>L>0. Along the feasible stationary branch the value derivative
in penalty is 2t^2>0. Its limiting value is I*v at lambda_loc, so its loss
is strictly below I*v for every L<=lambda<lambda_loc. This proves feasible
axis-beating configurations on that entire interval; it does not alone
prove they beat every other non-axis branch.

## Lower internal orbit exchange on the same ray

**Verified by exact certificate; final independent audit pending.** For
S=3/10 and I=99999/100000 there is a unique global exchange within the
rational penalty band in `certificates/unequal-low-exchange-v1.json`,
centered near T=0.000604922947263232847 with half-width 10^-10.
Both competing orbits have first-feature stronger and chamber pair
(++-+,++-+). The larger-ratio orbit wins below T, both win at T, and
the smaller-ratio orbit wins above T within this band. Restoring simultaneous
weight-sign symmetry gives exactly 2, 4, 2 configurations, respectively.
This is an orbit exchange, not an activation change.

The seven defining equations are three scale-eliminated stationarity
equations for each shape and the cleared equality of their objective values.
The certificate stores all equations and a rational cube of radius 10^-40;
an exact contraction proves one joint root. Uniform branch contractions,
positive Hessians and axis-beating inequalities hold across the penalty
band. A six-chart cover with 7,370 leaves excludes all other global
configurations. The common-chart exclusion retains two disjoint root boxes;
it does not assume a single stationary branch. The stronger-orbit
interference exceeds 0.55 and the other is below 0.5. Since each stationary
value has derivative 2t^2, their difference is strictly increasing. This
proves the ordering and uniqueness of the exchange within the stated band.
Displaced false tie roots and a false axis-optimality claim are rejected.

Recover the original parameters from each selected root (d,f,g) by
rho=B/T, w1=+sqrt(rho), w2=-d*sqrt(rho),
b1=rho*d*f and b2=rho*d*(1-d+d*g), and include simultaneous weight reversal.
The minimum is K-B^2/T, using the fixed-parameter common-chart polynomials
exported by the checker. These formulae apply to both co-winners at T.

Replay with the repository Python, `-X int_max_str_digits=0`, and
`experiments/check_unequal_low_exchange.py --input
certificates/unequal-low-exchange-v1.json --report <fresh-path>`.
This local theorem alone does not classify the entire lower ray.

## Exact continuous disappearance

**Verified.** `certificates/unequal-activation-ray-threshold-v1.json` proves
that C=lambda_loc, approximately 0.012602330185764635, is the true
disappearance threshold. The two equations E(0,f)=0 and 2N(0,f)*lambda-V(0,f)=0
have a uniquely certified root in the stored rational box of radius 10^-40.
Only the two first-feature axis configurations minimize at C and above it.
The disappearance is continuous, and there is no finite non-axis co-winner
at C.

Here is the global comparison. All competitive squared signals are below
25. For d<.01 the same scalar inequalities force .95<rho<1.25, so a weak
output which is not fully active has prediction at most .028 and already
loses to the axes. The reversed feature orientation is impossible too:
its more important but weaker output has loss at least v*(1-c)^2, with
c<.0025. This exceeds I*v/(1+I), contradicting the loss ordering required
by optimal feature assignment and the total bound I*v. The remaining
possibility is the first-feature-strong affine branch just classified.
Its strict inequality lambda(d)<lambda_loc for every positive d excludes
stationarity at C. This argument resolves the entire small-ratio interval,
including ratios arbitrarily close to zero.

For .01<=d<=1 an independent six-chart Bernstein cover at the isolated
penalty excludes every finite non-axis global candidate by its axis gap or
nonzero stationary equations, in 34 leaves. Thus all winners at C are axes.
The feasible branch below C proves that this is the actual threshold;
strict penalty monotonicity then excludes non-axis winners above it.
Compactness forces subthreshold winners to approach the axis set as lambda
increases to C. The checker rejects both a displaced false endpoint root
and a false global axis-optimality claim at the known activation interface.

Replay `experiments/check_unequal_affine_continuation.py --report <fresh-path>`
and `experiments/check_unequal_activation_ray_threshold.py --input
certificates/unequal-activation-ray-threshold-v1.json --report <fresh-path>`.
Use the repository environment and `-X int_max_str_digits=0` for the latter.

## Global selection from activation through disappearance

**Verified.** `certificates/unequal-activation-upper-ray-v2.json` excludes
every competing branch from the right endpoint of the activation band
through the isolated disappearance band, in 626 Bernstein leaves.
Penalty monotonicity and the already global interface root give the uniform
interference upper bound t<=427605264281/10^12 for every later global winner.
The exact bound comes from the interface root enclosure, not a rounded
numerical optimum.

The comparison includes the axis trial, a fixed feasible interface trial,
the interference bound and all necessary stationary equations. Centered
affine biases must satisfy their actual weak-corner feasibility inequality.
The reversed feature orientation is also excluded whenever its weak-feature
loss exceeds its strong-feature loss, by the exact swap comparison.
For d>=.01, these predicates exclude every chart except the first-oriented
affine family with d<11/20. The common chamber close to the interface uses
geometrically spaced penalty panels so that the strict root separation is
resolved without treating a small positive margin as zero.

For d<.01 the scalar and orientation arguments of the continuous-threshold
proof leave the same affine family. That family's strict penalty monotonicity,
feasibility interval and exact axis limit provide precisely one physical
stationary shape for every L<lambda<C, and its value is below I*v. Global
attainment and the exhaustive exclusions therefore identify it as the
unique winning sign orbit. There are exactly two configurations throughout.
At and above C there are exactly the two axes, by the threshold theorem.
Together with the activation-band certificate this classifies all penalties
from just below L to infinity, with no gap or extra transition above L.

Replay `experiments/check_unequal_activation_upper_ray.py --report <fresh-path>`.
All endpoint, branch and root certificates are hash-checked dependencies.
The shared global checker has already rejected the false axis-optimality
claim at this interface; no sampled comparison supplies the global conclusion.
