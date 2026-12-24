# Unequal-importance join of continuous and discontinuous disappearance

**Verified local analytic consequence with an exact seed certificate;
neighborhood size unquantified and final independent audit pending.**
This promotes the previously local cubic-zero condition to an actual global
disappearance-type boundary near the equal-importance point S0. It does
not classify the full rays at smaller penalties or the entire normalized
domain.

## The local global theorem

Let S0 be the unique root in (0,1) of

    144*S^6-360*S^5+129*S^4-12*S^3-26*S^2-4*S+1=0,

and let C0 be its positive equal-importance disappearance penalty.
There is a neighborhood of (S0,1) such that, for normalized I<1 there,
the actual global disappearance type is selected by the sign of

    c3(S,I)=2*I*v*kappa_star - q^2*(1-theta_star)^4/6.

Here q=1-S, kappa_star=3*(q-2*theta_star)/4, and theta_star is the
unique root of C_red,theta=0 in (0,q/2), as specified in
`corrected-local-bifurcation.md`. Equivalently the transition curve is

    I=I_cubic(S)=4*q*(1-theta_star)^4 /
                 [3*(1+3*S)*(q-2*theta_star)].

If c3>=0, C=lambda_loc=(I*v-C_true)/2 and disappearance is continuous.
Only the two first-feature axes minimize at and above C. If c3<0,
C>lambda_loc and exactly one non-axis sign orbit coexists with those
axes at C, giving four configurations; only the axes remain above C.

In both cases, immediately below C exactly one non-axis sign orbit wins
(two configurations), with feature 1 stronger and original chamber pair
(++-+,++++). There is no internal exchange or activation change within
this local terminal interval. At c3=0 the positive reduced quartic selects
the continuous endpoint; it does not create a finite extra co-winner.
The cubic-zero curve is strictly decreasing in S near S0, so its portion
with I<1 lies at S>S0. This supplies the unequal continuation of the
equal-importance change of disappearance type.

## Uniform exclusion of remote competitors

At the base triple (S0,1,C0), the complete equal-importance dense theorem
has only the four axes as global winners. Competitive compactness is
uniform on a small parameter neighborhood with positive penalty. If a
sequence of nearby global winners stayed outside fixed neighborhoods of
the axes, a convergent subsequence would produce a non-axis base-point
winner, contradicting that theorem. Thus all nearby global winners are
near one of the two axis sign orbits.

For I<1, non-axis winners satisfy the uniform first-feature signal bound
a>1-1/sqrt(2). This excludes an entire neighborhood of the second-feature
axis, whose first signal is zero. The second-feature axes themselves have
loss v>Iv. Hence all nearby non-axis winners approach the first-feature
axis, with simultaneous sign reversal accounting for its two signs.

The axis-limit proof in `milestone-5-finite-threshold.md` bounds
kappa=(a-1)/t and theta=b1/t uniformly for competitive sequences approaching
the axis. The weak output is fully active there and has exactly its
centered bias. A competitive sequence tending to (S0,1,C0) has quotient
at least its penalty, tending to C0. The limiting quotient has maximum
C0 only at the unique minimizing slopes of C(kappa,theta). Therefore
the slopes converge to (kappa_star,theta_star), not to another algebraic
branch. All constants in this localization can be chosen uniformly near
S0 because it is an interior sparsity and C0>0.

## Reduced quotient and its exact branch

Use a=1+kappa*t, c=t^2/a, b1=theta*t and
b2=mu*(1-c+t), with t>0. Divide the reconstruction excess E-Iv by t^2
and extend its mixed finite/affine chamber formula analytically to t=0.
Its nuisance Hessian in (kappa,theta) is positive definite at the base
slopes. The implicit function theorem gives unique analytic minimizing
nuisance values near them, independent of lambda because the penalty
is 2*lambda*t^2. The preceding global localization forces every nearby
global non-axis winner onto this nuisance branch.

Define its analytic quotient Q by

    J-Iv=2*t^2*(lambda-Q(S,I,t)).

The exact expansion is

    Q=lambda_loc-(c3/2)*t-(c4_reduced/2)*t^2+O(t^3).

The coefficient calculation includes the next-order nuisance minimization;
using the unminimized quartic would be incorrect. The seed certificate
proves c4_reduced>0. Consequently, on a sufficiently small fixed interval
0<=t<=delta and a sufficiently small parameter neighborhood, Q_tt<0.
All slopes and biases are physical there: theta remains strictly between
zero and one, the strong signal stays near one, and the weak centered
bias stays near mu>0. Thus for t>0 the chambers remain (++-+,++++).

The actual threshold is

    C(S,I)=max_{0<=t<=delta} Q(S,I,t).

To justify the global equality, first choose delta inside the strictly
concave local chart and the associated global-localization neighborhood.
Then shrink the parameter neighborhood so that the maximum lies below
delta/2 and its penalty lies in the localization neighborhood of C0.
If c3>=0, Q_t(0)<=0 and the unique maximum is at zero. If c3<0,
Q_t(0)>0 and strict concavity gives exactly one positive root Q_t=0,
which is the maximum. Below that maximum a physical local trial strictly
beats the axes. At the maximum no local point beats them, and any global
winner outside the local chart has already been excluded. This proves
global optimality of the axes there and the asserted finite co-winner
exactly when the maximum is at t>0. Penalty monotonicity gives axis
exclusivity at every larger penalty, not only within the local neighborhood.

For a subthreshold non-axis global winner, stationarity gives

    lambda=Q+(t/2)*Q_t,  Q>lambda,  Q_t<0.

On this descending portion the derivative of the right side is
(3/2)*Q_t+(t/2)*Q_tt<0. Therefore there is at most one competitive
stationary root. Existence supplies it immediately below C. The reduced
curvature is -6*t*Q_t-2*t^2*Q_tt>0; together with the positive nuisance
Hessian this excludes a winning fold or a continuous family at positive t.

## Root-selection equations, labels and joins

For c3>=0 use C=lambda_loc and the positive-branch algebraic definition
of theta_star. For c3<0 select the unique root Q_t=0 in (0,delta),
together with the two nuisance stationarity equations and their local
isolating neighborhoods; set C=Q there. These are algebraic equations
because the original chamber formula is rational with positive denominators.
The same nuisance equations and lambda=Q+(t/2)*Q_t, with Q>=lambda,
select all non-axis winners in the local terminal interval. Weights are
(sqrt(a),-t/sqrt(a)) and their simultaneous reversal; the biases are those
specified above, and the minimum is Iv+2*t^2*(lambda-Q).

At I=1 the equal-importance theorem restores both feature orientations:
four non-axis configurations just below disappearance, eight at a nearby
discontinuous endpoint, and four axes at a continuous endpoint. For I<1
the first-feature orientation alone survives, producing the counts stated
in the theorem. No participation boundary is present in this neighborhood,
since lambda_loc remains strictly positive.

For descriptive asymptotics, on the discontinuous side let c3 tend to
zero with c4_reduced positive. Then

    t_C=-c3/(2*c4_reduced)+O(c3^2),
    C-lambda_loc=c3^2/(8*c4_reduced)+O(|c3|^3).

At c3=0, the winning interference below C satisfies
t^2~(C-lambda)/c4_reduced. These follow from the analytic quotient and
are not substitutes for the exact root conditions.

## Exact evidence and remaining scope

`certificates/unequal-tricritical-seed-v1.json` records rational isolating
intervals and strict signs for lambda_loc, the slope Hessian, the reduced
quartic, partial_I c3 and the numerator of the total S derivative of c3
along theta_star. The last two signs imply I_cubic'(S0)<0. The checker
rejects a falsely reversed crossing and replays the coefficient identities
and the exclusion of an extraneous resultant root.

Replay `experiments/check_unequal_tricritical_seed.py --report <fresh-path>`.
The global inputs are `milestone-4-complete.md`,
`milestone-4-dense-rays.md`, the axis-limit theorem in
`milestone-5-finite-threshold.md`, and `milestone-6-orientation-bound.md`.
This is an unquantified local global theorem. Its delta and parameter
neighborhood must not be treated as explicit numerical rectangles. The
lower parts of nearby rays and the remaining normalized parameter regions
still require separate certification.
