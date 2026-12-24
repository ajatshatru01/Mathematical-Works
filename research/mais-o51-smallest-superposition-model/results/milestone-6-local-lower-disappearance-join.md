# Local unequal join at the lower disappearance crossing

**Verified local global theorem, with exact seed checks; neighborhood size
unquantified and final independent audit pending.** Let Sx be the known
equal-importance crossing near 0.501658, where the finite common-chamber
orbit ties the axes at the continuous axis threshold. This theorem continues
that join to I<1. It does not classify the entire rays at smaller penalties.

## Boundary and phase ordering

In a neighborhood of (Sx,1), let u(S,I)=(I*v-C_true(S))/2 be the optimized
first-axis local threshold. Let Cs(S,I) be the axis-tie penalty of the
unique continued finite common-chamber sign orbit. Both are analytic
there. The actual global disappearance threshold is

    C(S,I)=max(u(S,I),Cs(S,I)).

There is a unique local analytic meeting curve S=X(I), with X(1)=Sx,
selected by Cs=u. Its derivative X'(1) is strictly negative. For I<1:

* If S<X(I), then Cs<u=C. There is exactly one local internal exchange
  T, with T<Cs<u. The finite common orbit wins below T in the local
  neighborhood; at T it ties the small-interference affine-weak orbit;
  that orbit wins until u and merges continuously into the first-feature
  axes. Counts are 2, 4, 2, then 2 axes at and above u.
* If S>X(I), then u<Cs=C. The finite common orbit remains the sole global
  sign orbit in the terminal subthreshold neighborhood and coexists with
  the two axes at C. Counts are 2, 4, 2; there is no local internal
  exchange before disappearance.
* At S=X(I), C=Cs=u. The finite common orbit coexists with the two axes,
  giving four configurations. The affine-weak branch has reached t=0
  and contributes no additional non-axis configuration. Immediately
  below C the common orbit wins alone in this neighborhood.

All retained non-axis winners have feature 1 stronger. The finite orbit
has original chambers (++-+,++-+), and the small-interference orbit has
(++-+,++++). No activation interface or continuous minimizing family
occurs at positive interference in the neighborhoods used here.

## Exact nondegenerate seed

Use the equal single-output common moments A0(S,h),B0(S,h), and write
D=2*q/3-v. Its symmetric threshold quotient is

    M(S,h)=2*B0(S,h)^2/D-A0(S,h).

The exact seed equations in (S,theta,h) are

    C_red,theta(S,theta)=0,
    4*B0*B0_h-D*A0_h=0,
    M(S,h)-(v-C_red(S,theta))/2=0.

The certificate isolates one joint root in a rational cube of radius
10^-40, inside the previously certified Sx bracket. A rational contraction
proves existence and uniqueness and rejects a displaced false crossing.
The threshold physical interference at the root is t_s=D/(2*B0)>0.

It also verifies the positive full reduced shape Hessian of the common
orbit, the positive axis slope Hessian, c3>0 at the axis, and the strict
negative common single-feature signal derivative. The scale curvature
is positive, so the common physical stationary root is nondegenerate.
All signs come from rational intervals, not the numerical root proposal.

At the seed, optimized envelope derivatives give

    partial_S(Cs-u)=partial_S M-partial_S u > 0,
    partial_I(Cs-u)=v/(4*t_s^2)+u/2-v/2 > 0.

Partial S derivatives here hold h and theta fixed; their optimized
derivatives vanish by the first two seed equations. To obtain the I
formula, use partial_I Cs=(v-R2_s)/(2*t_s^2) and, at equal importance,
R2_s=(v-2*u*t_s^2)/2. Also partial_I u=v/2. The two strict signs give
the meeting curve and X'(1)=-partial_I(Cs-u)/partial_S(Cs-u)<0.

## Global localization and feature labels

The established equal-importance global crossing theorem has precisely
the finite common orbit and four axes as global winners at the base triple.
Uniform competitive compactness therefore confines all nearby global
winners to their disjoint neighborhoods. The global first-feature signal
bound a>1-1/sqrt(2) removes non-axis winners near the second-feature axis
when I<1; that axis itself has value v>Iv.

In the finite common neighborhood the positive Hessian gives a unique
analytic stationary branch. Its feature orientation follows from the
antisymmetric response calculation used in
`milestone-6-local-exchange-unfolding.md`: the strictly negative single-
feature signal derivative and positive antisymmetric Hessian imply z_I<0,
where a=t*exp(z), c=t*exp(-z). Since z=0 at I=1, the continued orbit has
a>c when I<1. This is the unique physical branch near the symmetric seed,
not two independently chosen orientation roots.

Near the first-feature axis the bounded-slope axis-limit theorem forces
the unique leading slope root. The positive slope Hessian eliminates
the nuisance coordinates analytically. The positive cubic gives a
stationary penalty map

    lambda=u-(3*c3/4)*t+O(t^2),

whose derivative at zero is strictly negative. Hence there is exactly one
small physical non-axis stationary branch when lambda<u and none when
lambda>=u in this neighborhood. Its value Va is strictly below Iv when
lambda<u, and its interference tends to zero at u. Its nuisance variables,
interference and value have analytic signed extensions across lambda=u;
the extension with negative t is used only to apply the implicit function
theorem, never as a physical candidate.

Thus all nearby global winners are among the continued common orbit,
the physical affine-weak branch and the first-feature axes. No unrestricted
projection benchmark is used in this global exclusion argument.

## Exchange and threshold comparison

Write Vs for the finite common value. At the seed, the derivative of
Vs-Va with respect to lambda is 2*t_s^2>0. By continuity this derivative
remains strictly positive throughout a suitably small neighborhood.
The implicit function theorem therefore gives exactly one local analytic
root T of Vs=Va using the signed extension of Va.

If Cs<u, then at lambda=Cs we have Vs=Iv>Va, so T<Cs<u. The root is
physical. Below T, Vs<Va and Vs<Iv; above T but below u, Va<Vs and
Va<Iv. At u only axes remain, since the common orbit already exceeds
Iv. This proves the first case and the ordering T<Cs<u.

If Cs>u, at lambda=u the common value is below Iv=Va. The strictly
increasing difference implies Vs<Va for all lower nearby penalties.
Above u the small physical branch is absent, and Vs stays below the axes
until Cs. Thus there is no physical internal exchange in this local
terminal interval. At Cs exactly the common orbit and axes coexist.

If Cs=u, the same monotonicity makes the common orbit strictly better
than the small branch below their meeting penalty. At the meeting,
the small branch is the axis itself. Positive finite-root Hessians and
the simple axis penalty map exclude additional isolated or continuous
families in the stated neighborhoods.

Each feasible family supplies its threshold lower bound. At the larger
of Cs,u the preceding exhaustive comparison leaves only axes and, when
appropriate, the finite common orbit; hence the lower bound is the true
global threshold. Strict penalty increase at every non-axis configuration
then establishes axis exclusivity for every larger penalty, including
outside the initially chosen local neighborhood.

## Exact root selection and evidence

### Cubic contact of the exchange with disappearance

The preceding local theorem gives a more precise boundary relation. Put
delta=u-Cs, and restrict to the side delta>0. Near any point of the local
meeting curve, the physical exchange satisfies

    Cs-T = delta^3 K(S,I),

where K is analytic and strictly positive in a sufficiently small
neighborhood. On the meeting curve its value is

    K = 16/(27*c3^2*t_s^2).

Here c3 is the reduced axis cubic coefficient and t_s is the finite
common orbit's interference at the meeting point. Consequently

    u-T = delta + delta^3 K(S,I).

These statements concern the local branches already globally exhausted
above; they introduce no additional global coverage assumption.

To prove the relation, set d=u-lambda. Analytic elimination at the axis
gives the excess objective -2*d*t^2+c3*t^3+O(t^4), with c3>0.
Its nonzero stationary branch has t=4*d/(3*c3)+O(d^2), hence

    Va-Iv = -d^3 B(S,I,lambda),   B(S,I,u)=32/(27*c3^2)>0.

The signed analytic continuation used above makes this an analytic
factorization on both sides of d=0. For the common branch,

    Vs-Iv = (lambda-Cs) A(S,I,lambda),

where A is analytic and positive, and A(S,I,Cs)=2*t_s^2 by the
envelope identity. The equality at lambda=T, with Delta=Cs-T, becomes

    Delta*A(S,I,Cs-Delta) = (delta+Delta)^3 B(S,I,Cs-Delta).

The derivative with respect to Delta at delta=Delta=0 is A>0.
Since partial_S(Cs-u)>0, delta together with I is a valid local
parameter coordinate. The analytic implicit function theorem gives
Delta(delta,I). Differentiating this equation at delta=0 gives
Delta=Delta_delta=Delta_delta_delta=0. Analytic division therefore
gives Delta=delta^3 K, with K at delta=0 equal to B/A, as claimed.
Continuity makes K positive after shrinking the neighborhood.
This also verifies the strict ordering T<Cs<u without a numerical
comparison of three nearly coincident penalties. At delta=0 the
small branch is the axis, so this contact adds no configurations.

**Status:** analytic consequence of the verified local theorem and its
positive seed conditions; final independent audit pending. The
neighborhood remains unquantified.

Select Cs by the common-chamber stationarity equations and objective Iv
in the continuation neighborhood of the isolated finite seed. Select u
by C_red,theta=0 with 0<theta<q/2. The meeting curve is Cs=u with S in
the seed neighborhood. For Cs<u, select T by the two stationary branch
systems and equality of their exact values, imposing positive t on the
axis branch and T<Cs<u. Strict slope order proves uniqueness of this root.
All are polynomial equations after clearing their positive denominators.

Recover the common root's weights and biases by the standard positive
scale rule rho=B/T and (sqrt(rho),-d*sqrt(rho)),
(rho*d*f,rho*d*(1-d+d*g)). Recover the axis branch by
a=1+kappa*t, c=t^2/a, b1=theta*t, b2=mu*(1-c+t) and
(sqrt(a),-t/sqrt(a)). Include simultaneous weight reversal and, exactly
when specified above, the two first-feature axes. Compare Vs,Va,Iv with
the ordering already proved to obtain the minimum.

The seed witness is `certificates/unequal-lower-disappearance-join-v1.json`.
Replay `experiments/check_unequal_lower_disappearance_join.py --input
certificates/unequal-lower-disappearance-join-v1.json --report <fresh-path>`
with `-X int_max_str_digits=0`. The global dependencies are
`milestone-4-global-crossing.md`, the completed equal-importance diagram,
the axis-limit theorem, and the global unequal orientation bound.
The continuation neighborhood remains existential; the theorem makes no
claim about remote low-penalty phases outside it.
