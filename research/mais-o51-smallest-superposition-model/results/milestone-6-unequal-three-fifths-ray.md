# Unequal-importance whole ray at S=3/5, I=9/10

**Status: verified, exact computational certificate.** This closes the first
whole-ray proof requested in Milestone 6. The unrestricted general selector has
not yet returned its full ray for comparison. This is not a claim that the
remaining two-parameter phase classification or Milestone 7 audit is complete.

## Statement and exact recovery

Use exactly the objective and independent input law in `PROBLEM.md`, with
S=3/5, I=9/10 and lambda>0. A sign orbit identifies only simultaneous reversal
of the two weights; it does not identify feature interchange. Let C be the
certified disappearance threshold in `unequal-three-fifths-threshold.json`:

    26911928841284326099348 / 10^24 <= C
        <= 26911928841284326099349 / 10^24.

For every 0<lambda<C, there is exactly one globally minimizing sign orbit.
Its first feature has strictly larger weight magnitude, its weight signs are
opposite, both biases are positive, and both activation codes are `++-+`.
There is no internal activation change, non-axis tie, or exchange of global
orbits anywhere in this open interval. The orbit depends analytically on
lambda. At C there are exactly four configurations, the same non-axis orbit
and the two first-feature axes. Above C only those two axes minimize.

Here is a complete algebraic recovery rule. Write rho=w1^2 and
d=|w2/w1|. Use

    a=rho, c=rho*d^2, z=-rho*d,
    b1=rho*d*f, b2=rho*d*(1-d+d*g).

For a unit-scale prediction define M(alpha,z,b)=E[(alpha X+zY+b)_+^2]
and N(alpha,z,b)=E[X(alpha X+zY+b)_+]. The expectation in the second
feature uses its own target, which has the same distribution. In the common
`++-+` chamber set

    A = M(1,-d,d*f) + (9/10) M(d^2,-d,d*(1-d+d*g)),
    B = N(1,-d,d*f) + (9/10) N(d^2,-d,d*(1-d+d*g)),
    T = A + 2*lambda*d^2, K=19/75.

The exact polynomials are reconstructed by `systems()[1,'++-+']` in the
checker, using N=(partial_alpha M)/2 before substituting alpha. In the panel
of `unequal-three-fifths-ray.json` containing lambda, select the unique root
in its open (d,f,g) box of the three polynomial equations

    2*(partial_x B)*T - B*(partial_x T) = 0,  x=d,f,g.

There is exactly one such root for 0<lambda<=C. If lambda lies on a panel
endpoint, either adjacent box selects the same root. Recover rho=B/T and

    (w1,w2,b1,b2) =
      (+sqrt(rho),-d*sqrt(rho),rho*d*f,rho*d*(1-d+d*g))

and its simultaneous weight reversal. The minimum loss is K-B^2/T.
The two axes are (w1,w2,b1,b2)=(+/-1,0,0,1/5), with loss 21/250.

## Exhaustive comparison

Dependencies are the positive-penalty existence and scalar bounds, the
opposite-sign and positive-bias theorems in
`milestone-5-unequal-participation.md`, opposite-sign scalar bias uniqueness,
the equal-magnitude exclusion at unequal importance, regularization
monotonicity, and the independently replayed threshold certificate.

Normalize by the larger squared weight rho, with 0<d<=1. If the larger-signal
output were fully active at a global minimum, its uniquely minimizing affine
bias would be mu*(1-rho+rho*d)>=rho*d. This says
mu>=rho*(mu+(1-mu)*d). It implies the smaller-signal centered bias
mu*(1-rho*d^2+rho*d)>=rho*d, since d^2<=1. Bias uniqueness then makes both
outputs affine. The established centered affine lower bound excludes this
at a positive-penalty non-axis global minimum. Thus the larger-signal output
is `++-+`. The smaller output has exactly three possibilities:
`++--`, `++-+`, or `++++`. Assign importance 1 or 9/10 to the larger signal.
These are the six cases checked; no feasible winning sign or bias case is
discarded numerically.

For each case the loss after the bias parametrization is

    K_case - 2*rho*B_case + rho^2*T_case,
    T_case=A_case+2*lambda*d^2>0.

In the fully active smaller output, replace its bias by its centered optimum;
its constant contribution is its importance times v, and its A,B coefficients
are the centered moments. The other two finite bias intervals are
d*(1-d)*g and d*(1-d+d*g), respectively. All shape coordinates are in [0,1].
Closed endpoints deliberately overlap for the exclusion proof.

Every live optimal scale is rho=B_case/T_case with B_case>0. On the threshold
root box the checker proves the exact polynomial inequality
(K-(9/10)v)*d-B/2>0. Since the threshold scale is (K-(9/10)v)/B,
its interference exceeds 1/2. Monotonicity gives t>1/2 for every earlier
winner. The scalar bound on either squared weight is below 12 because
3v/q=7/10<(11/13)^2. Consequently d=t/rho>1/24 throughout the target ray.
The replay verifies these prerequisites, rather than trusting a sampled t.

There are 27 closed penalty panels [k/1000,(k+1)/1000], k=0,...,26,
whose union contains [0,C]. Each has a strictly feasible rational trial in
the common chamber. Its scale is optimized exactly at the variable lambda,
so its loss is K-Bw^2/Tw. The polynomial

    (K_case-K)*T_case*Tw + Bw^2*T_case - B_case^2*Tw

being positive proves that case's scale-optimized loss exceeds this feasible
trial. The polynomial T_case/2-d*B_case being positive excludes interference
at least 1/2. At a global winner every shape derivative
2*B_x*T-B*T_x vanishes. A nonzero derivative, or a nonzero component after
an invertible rational preconditioner, is therefore also an exclusion.
The loss is C1 across the activation interfaces. At d=1 the same physical
variation is available across the two orientation charts; equal magnitudes
are already excluded by the unequal-importance theorem. No one-sided
stationarity assumption is used at a physical interface.

Exact Bernstein subdivision proves a disjunction of these exclusions over
all five other cases and outside one open box in the remaining case. The
boxes have 0<d,f,g<1 and d<1. The completed replay uses 2,065 exclusion
leaves; no unresolved region is accepted.

## Uniqueness, existence, and interfaces

Inside each remaining box, let F=K-B^2/T. Its Hessian has positive common
denominator T^3. The checker independently constructs its polynomial
numerator matrix:

    H_ij = -(2*B_i*B_j+2*B*B_ij)*T^2
           +2*B*(B_i*T_j+B_j*T_i)*T
           +B^2*T_ij*T-2*B^2*T_i*T_j.

A constant invertible rational congruence gives bounds m_ii>0 and absolute
off-diagonal bounds m_ij with 4*m_ij^2<m_ii*m_jj. Scaling the diagonal to one
makes the three-by-three matrix strictly diagonally dominant and positive
definite. These are Bernstein bounds over the entire box and penalty panel,
not Hessians sampled at a root. Hence F is strictly convex there and has at
most one stationary point.

For 0<lambda<C the threshold orbit supplies a strict axis-beating trial.
Existence therefore supplies a non-axis global winner; all exclusions put
it inside the box. This proves existence of the selected stationary root
without interpreting an approximate root as an existence certificate.
Strict convexity proves uniqueness. The non-axis threshold winner is also
inside the final box by the same comparisons and interference bound.
The positive-definite Hessian gives the analytic implicit function theorem.
Uniqueness identifies overlapping local branches, including at panel joins.
Because every box is strictly inside the same chamber, no activation interface
or orbit exchange can occur. Sign restoration gives two configurations.

This proof does not assert existence of the stationary root throughout the
small portion C<lambda<=27/1000; no such assertion is needed.

## Replay and adversarial audit

From the repository root, use the existing environment:

    .venv/Scripts/python.exe research/mais-o51-smallest-superposition-model/experiments/check_unequal_three_fifths_ray.py

The checker replays the separate threshold proof, checks panel coverage and
compact-domain prerequisites, rejects a missing first panel, and rejects a
deliberately false global axis-optimal claim at lambda=1/100 using its actual
Bernstein positivity routine. Direct piecewise integration independently
checks all six oriented chamber formulas at rational physical configurations.
The final full replay passed 27 panels and 2,065 exclusion leaves. The record
`unequal-three-fifths-ray-replay.json` contains package versions and core input
hashes; it is not a standalone export manifest or an external audit.

Numerical root finding is used only by `--generate` to propose rational boxes
and trials. It is not used in replay, global exclusion, root existence, or
uniqueness. Floating conversion used to propose a small rational congruence
has no proof authority: the resulting congruence and every sign are checked
exactly. Python optimization mode is rejected so assertions cannot disappear.

## Dual ray

Feature swap gives the complete ray at S=3/5, I=10/9. Its threshold is
(10/9)C. Feed normalized penalty (9/10)*lambda to the rule above, exchange
the weights and biases, and multiply the minimum loss by 10/9. Original
feature 2 has the larger magnitude and both chambers remain `++-+`.
The counts are again two, four, two below, at, and above disappearance.

## A nonempty region without internal transitions

**Verified analytic consequence; neighborhood radius not quantified.** There
is an open neighborhood of (S,I)=(3/5,9/10) in the normalized parameter plane
on which the same entire-ray pattern holds. The threshold and its isolated
non-axis orbit are analytic in this neighborhood.

For this claim use the symbolic versions of the six moment charts before
substituting S,I. All denominators remain positive. The threshold replay's
strict finite exclusion and concavity inequalities persist under a sufficiently
small perturbation. Its strict positive lower trial and strict separation from
the axis quotient limit also persist; these are the attainment argument of
the threshold proof. The isolated threshold root continues by the implicit
function theorem and remains the unique threshold orbit. Shrink the
neighborhood so its threshold is below 27/1000, its interference exceeds
1/2, and the scalar squared-weight bound remains below 12.

The present 27 panels, all rational boxes, and all rational preconditioners
can now be kept fixed. Every exclusion leaf and every local curvature bound
is strict and there are finitely many of them, so they persist together.
Bias boxes remain inside the same chamber with d<1. At every positive penalty
below the perturbed threshold, existence and interference monotonicity give
a global winner in a retained box exactly as above. Its uniqueness and
analyticity follow from the same curvature argument. This proves a genuine
open phase region with no internal exchange; it does not locate that region's
maximal boundary or show how it meets I=1 or the participation cutoff.
