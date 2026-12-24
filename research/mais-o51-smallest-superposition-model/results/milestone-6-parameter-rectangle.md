# Quantifying the anchor phase neighborhood

**Superseding enlargement, 2026-12-05.** The completed certificate
`certificates/unequal-parameter-rectangle-local-v1.json` establishes the
closed rectangle |S-3/5|<=10^-7, |I-9/10|<=10^-7 for the complete ray.
All 27 panels and the threshold prerequisites passed, using 2,248 exclusion
leaves. All recorded source hashes match. The computation took about
68 minutes 40 seconds; the final independent audit remains pending.
The preceding radius 10^-11 below is retained as historical evidence.

The new checker `experiments/certify_unequal_parameter_rectangle_local.py`
uses `local_parameter_bernstein_margin.py`. First parameter derivatives
at the anchor are bounded separately on each shape leaf by Bernstein
coefficients. Higher parameter terms are bounded by exact coefficient
norms on the outer rectangle of radius 10^-4. Their sum bounds parameter
variation by the mean-value theorem; the same positive margins and Hessian
conditions used below then apply. False sign and nonlinear parameter-tail
claims are rejected before certification. The full replay uses a fresh
checkpoint and report; resuming an existing checkpoint is not an independent
replay. The radius is a sufficient certificate bound, not a phase boundary.

Status: **verified, exact computer-assisted whole-ray rectangle**. The
expanded replay `certificates/unequal-parameter-rectangle-expanded-v1.json`
certifies |S-3/5|<=10^-11, |I-9/10|<=10^-11, with all 27 panels and 2,248
exclusion leaves. It completed in 844.62 seconds (14 minutes 5 seconds).
All recorded source hashes match. This improves the radius by a factor of
10^9. The earlier, weaker full
replay `certificates/unequal-parameter-rectangle-v1.json` passed all 27 panels
and 2,248 exclusion leaves. It certifies the closed rectangle
|S-3/5|<=10^-20, |I-9/10|<=10^-20. The run completed in 4,221.56 seconds
(about 70 minutes 22 seconds including startup), with all source hashes
checked against the completed report. This document records the quantitative
extension and its exact proof obligations.
The unrestricted projection benchmark is deferred to Milestone 7; it is not
a hypothesis of this argument.

## Uniform polynomial bounds

Write theta=(S,I), theta0=(3/5,9/10). On a closed parameter rectangle
|S-3/5|<=e, |I-9/10|<=e, with 0<e<=1/100, all parameters belong to (0,1).
For a polynomial p in the shape, penalty and parameter coordinates let L be
an upper bound for |p_S|+|p_I|. The checker obtains L by summing absolute
monomial coefficients of both derivatives, weighting a penalty power k by
(27/1000)^k. The other coordinates have absolute value at most one.
The mean-value theorem gives |p(x,theta)-p(x,theta0)|<=e L uniformly.

An anchor Bernstein leaf with certified lower bound m>0 therefore remains
strictly positive whenever e<=m/(2L); a zero derivative needs no restriction.
For disjunctive exclusions, one positive predicate suffices at each leaf.
Different leaves may select different predicates. The finite cover remains
a global exclusion with the minimum of all selected rational bounds.

The packed integer Bernstein arrays are outward bounds scaled by
max(1,max|integer coefficient|)/(denominator*2^53). Subdivision retains this
scale and rounds outwards. Thus their margins, not merely their signs, are
valid rational lower bounds. Floating-point values only choose subdivision
directions or a rational congruence basis; they never certify an inequality.

For the ray Hessian, let a_i>0 be diagonal lower bounds and c_ij upper bounds
on absolute off-diagonal entries after a fixed invertible congruence. At the
anchor require a_i*a_j>4*c_ij^2. Let L_i and L_ij bound their parameter
variations. Impose e<=a_i/(2L_i), and, for each pair, impose

    e <= (a_i*a_j-4*c_ij^2)/(2 D_ij),
    D_ij = a_i*L_j+a_j*L_i+8*c_ij*L_ij+L_i*L_j+4*L_ij^2.

Because e<=1, these inequalities preserve positivity of
(a_i-e L_i)(a_j-e L_j)-4(c_ij+e L_ij)^2. Normalizing the diagonal gives
off-diagonal absolute values strictly below 1/2; the three-dimensional
matrix is positive definite by strict diagonal dominance.

## Threshold prerequisites

Use the same six oriented chamber charts as the independent anchor proof.
For optimized scale loss K-2*rho*B+rho^2*(A+2*lambda*d^2), put
D=K-I*v and E=B^2-D*A. The threshold quotient is E/(2*D*d^2).
Each D must be strictly positive throughout the parameter rectangle.
For the fixed rational threshold trial w, comparing its quotient to a
competing chart is the polynomial inequality

    E(w)*D*d^2 - E*D(w)*d(w)^2 > 0.

Here D(w) is the trial chart's parameter-dependent debt, which is independent
of shape. Structural powers of d may be removed because non-axis shapes
have d>0. The remaining desired branch is localized using stationarity
d*E_d-2E=E_f=E_g=0 and a fixed rational preconditioner.
Strict concavity of E/d^2 in the retained box follows from all signed
diagonal-dominance inequalities for a congruence of its negative Hessian
multiplied by d^4. Since 2D is a positive parameter-only factor this proves
uniqueness for the threshold quotient as well.

The existing jump-rectangle certificate is replayed on the larger domain
59/100<=S<=2/3, 4/5<=I<=1. It supplies positive threshold and non-axis
attainment; the current outer rectangle is contained in it. Additional
uniform checks establish 269/10000<C<27/1000, threshold interference
rho*d>1/2, and 3v/q<(11/13)^2. The last condition supplies rho<12.

## Entire subthreshold ray

Keep all 27 anchor penalty panels, trial shapes, root boxes and rational
preconditioners fixed. Extend each exclusion and Hessian bound by the
preceding parameter estimates. The trial scale remains positive by separate
uniform B(w)>0 and T(w)>0 checks. The polynomial loss gap is

    (K-Kw)*T*Tw + Bw^2*T - B^2*Tw.

Penalty monotonicity from the threshold root forces every subthreshold
global non-axis winner to have interference above 1/2; hence d>1/24.
The remaining exclusion predicates and stationarity conditions are exactly
those of the anchor proof. Compact attainment below C supplies a winner,
the exclusions localize every winner, and strict convexity proves uniqueness.
The implicit function theorem supplies local analytic continuation, and
uniqueness identifies branches at adjoining penalty panels.

By the completed replay, every parameter in the certified
rectangle therefore has feature 1 stronger, both chambers `++-+`, and two
configurations for every 0<lambda<C(S,I). There is no internal exchange or
activation transition; at C there are four configurations and above C there
are the two axis configurations. The original anchor theorem gives explicit
recovery of weights, biases and minimum loss from the unique selected root;
the same formulas with the actual S,I apply here.

The limiting radius from this method is a **certificate bound**, not a
claimed phase boundary. Bounds using absolute coefficients over the whole
unit parameter box can be very conservative. Enlarging the rectangle will
require tighter local derivative bounds or new subdivisions before any
limiting inequality can be interpreted as a mathematical transition.

## Stronger Hessian estimate: completed replay

The limiting conditions in the first replay are the late panels' curvature
pair (0,2), not a failed global competitor exclusion or an observed new
winner. A sharper sufficient bound is now implemented in the separate
`expand_unequal_parameter_rectangle.py`, preserving the first checker and
all its hashes. Its full replay passed. The final limiting label is now an
opposite-orientation common-chamber exclusion in panel 0, not a Hessian
failure. This is still a sufficient certificate margin, not evidence of an
actual competing global phase at the rectangle boundary.

For one pair set m=a*b-4*c^2>0 and
L=a*Lb+b*La+8*c*Lc. The exact perturbed lower comparison is

    g(e)=m-L*e+(La*Lb-4*Lc^2)*e^2.

Since La*Lb>=0, it suffices to impose e<=m/(4L) and
16*Lc^2*e^2<=m, together with the positive-diagonal bounds. Then g(e)>=m/2.
The second condition is enforced by a rational decimal bound, without
floating square roots. This removes an artificially adverse treatment of
the favorable La*Lb term and avoids bounding a quadratic error as linear
at radii as large as one. False oversized margins and negative-definite
matrices are rejected by the new controls.

The new driver also uses exact Poly.eval instead of expression expansion
for substitutions. This changes evaluation cost, not the polynomial being
bounded or the root-selection argument. Every resulting congruence and
Bernstein sign is checked again.

## Reproduction

Run `experiments/check_unequal_parameter_rectangle.py --report <fresh-path>`
using the repository virtual environment and the existing instrumented
supervisor. Default coverage is all 27 panels. Reports from `--panels N`
with N<27 are explicitly partial and cannot certify a whole-ray rectangle.
The report records exact radius, limiting inequalities, source hashes,
package versions and leaf count. The checker challenges the new margin
routine with a false global sign and an oversized parameter rectangle.

Still unresolved: maximal no-transition region, unequal-importance internal
exchanges and activation transitions, equal-importance unfoldings, and
exhaustive normalized-domain classification and joins. No Milestone 6
completion claim follows from this local rectangle.
