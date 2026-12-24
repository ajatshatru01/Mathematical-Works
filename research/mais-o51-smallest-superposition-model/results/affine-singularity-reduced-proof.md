# Reduced affine singularity: exact predicates and exclusion certificates

Status: **verified reduction; exclusion computations must retain their reported
unresolved boxes**. This document alone does not assert a complete exclusion.

## Coordinates and admissibility

Set q=1-S and h=1-f, with 0<q,d,h<1. Strong/weak feature importance w ranges
over all positive values; neither orientation is discarded. The scale is
rho=N/D>0, strong bias rho*d*(1-h), and weak bias
q*(1-rho*d^2+rho*d)/2. Write W for this last bias minus rho*d, multiplied
by D. The affine chamber has W>0; its activation seam has W=0.

The previous importance-elimination certificate gives the exact rational map
(q,d,h) -> (w,Lambda), and the stationary value V. Its denominators are
nonzero at every global winner. In the compact coordinates the scale
denominator is 3 times the original positive D. The degree-nine polynomial
H9 is 3(D-d^2*N), strictly positive by the weak signal-derivative theorem.
The reduced rational denominators have signs:

| Map | Denominator sign at global winners |
| --- | --- |
| w | negative: 2*d*(3*q-4)*H9 |
| Lambda | negative: 48*d*(d^2*h^3*q-3)*H9 |
| V and V-v | positive: 24*d*(3D) |
| V-w*v | positive: 24*(3D)*H9 |
| swap gap | negative: 24*d*(3*q-4)*(3D)^2*H9 |

Both V<=v and V<=w*v are necessary global comparisons. Another necessary
comparison is (w-1)*(Fweak-Fstrong)<=0: otherwise swapping physical features
strictly improves the objective. These are exact comparisons with feasible
competitors, not claims that the axes and swap exhaust all competitors.

## Singularity and the interior cubic condition

Let p/c=w and u/vv=Lambda be the reduced maps. For fixed q put

    wd=p_d*c-p*c_d, wh=p_h*c-p*c_h,
    ld=u_d*vv-u*vv_d, lh=u_h*vv-u*vv_h.

The parameter-map Jacobian vanishes exactly when wd*lh-wh*ld=0.
The builder factors this numerator into powers of d, 3q-4, H9 and one
degree-41 polynomial F. The first three cannot vanish at an admissible
global winner, so singularity requires F=0. None is removed on an unproved
genericity assumption.

To justify physical Hessian correspondence, first eliminate the unique
centered weak bias. Strong-bias stationarity solves scale as N/D with a
nonzero scale coefficient. The balance equation solves w with the strictly
nonzero coefficient proved in the importance-elimination certificate.
Scale stationarity solves Lambda. Thus the stationary solution manifold is
locally parameterized by (d,h), and its projection to (w,Lambda) is regular
exactly when the fixed-parameter physical stationary Jacobian is invertible.
At a stationary point that Jacobian is the physical Hessian up to invertible
equation and coordinate factors. Consequently a singular physical winner
must satisfy F=0, including at an activation interface by C2 matching.

Let X=wh*partial_d-wd*partial_h; this is tangent to fixed importance.
If X is nonzero, parameterize the stationary family by its flow. Writing
t=rho*d and R=2t^2, at a point with Lambda=lambda0 one has

    d J_lambda0(x(tau))/d tau = (lambda0-Lambda(tau))*R'(tau).

At F=0, Lambda'=0. A smooth interior local minimum therefore requires
J'''=-Lambda''*R'=0. Since t>0 this implies X(F)=0 or X(t)=0.
If X=0, both polynomial tests vanish automatically, so the exceptional
case is retained. At W=0 the third derivative need not match across chambers:
the seam is a separate case requiring only F=0, not this cubic equality.
This prevents an invalid interior smoothness assumption from excluding a
true seam winner.

The three necessary-condition cases are therefore: interior cusp F=X(F)=0;
interior stationary-interference degeneracy F=X(t)=0; and seam F=W=0,
always with the admissibility and competitor inequalities above.

## Exact subdivision and multipliers

All constructed polynomials have rational coefficients. Factors q,d,h,
1-q,1-d,1-h may be removed because they are strictly positive on the original
domain. Bernstein coefficient bounds are propagated by exact integer
de Casteljau subdivision, or outward integer bounds where explicitly stated.
A discarded leaf records the precise violated inequality or nonzero equation.
Unresolved leaves remain in the report.

The open-face rule uses nonnegative Bernstein coefficients with at least one
strictly positive coefficient on every admissible relative face. Faces at an
original cube endpoint are excluded by the parameter domain; interior split
faces are not. A false internal-face exclusion is explicitly tested.

For surviving boxes, linear programming proposes nonnegative combinations
of necessary inequalities and both signs of equality constraints. Only
integer-verified positivity accepts a proposal. Each polynomial's positive
normalization can differ: nonnegative multipliers still preserve the necessary
nonpositive signs. Strictly positive combination coefficients contradict
simultaneous feasibility. Numerical LP success by itself proves nothing.

The first independent replay verifies the reconstructed polynomials, all
dyadic leaf paths, prefix-free complete domain accounting and every recorded
leaf bound. It rejects both an omitted region and an unresolved box falsely
relabeled as excluded. Later multiplier witnesses require their own replay;
their existence is not automatically a final theorem.

## Evidence locations

### Feasible symmetric competitors

For each H=q/4 and H=q/2, take equal squared weight magnitudes r>0,
opposite signs, and both biases rH. These are feasible original-model
configurations for every q in (0,1). Write the single-output loss as
q/3-2Br+Ar^2. Its coefficients are checked directly against the chamber
loss in `check_affine_trial_cuts.py`. The full objective is

    (1+w)q/3 - 2(1+w)Br + [(1+w)A+2Lambda]r^2.

Here B>0, A>0, and Lambda>0. The feasible optimal scale is
r=(1+w)B/[(1+w)A+2Lambda]. A global candidate must have value no larger
than either trial value. The cut builder clears only denominators with
proved positive signs and removes only positive factors. Its restored
polynomial is exactly the numerator of candidate value minus trial value.
Positive cut values therefore exclude global optimality without requiring
the trial to be stationary or globally optimal.

The trial checker independently reconstructs both quadratic objectives,
verifies polynomial restoration, and checks the candidate and trial against
the original loss at an exact rational admissible point. False comparison
signs and false objective values are rejected. This validates the cuts,
not the completion of any cover that uses them.

The later trial-witness replay performs all multiplier sums with unbounded
integers, without running the proposing optimizer. Coverage accounting and
the earlier cover replays are separate obligations: a valid exclusion on
one box cannot substitute for accounting for the entire original cube.

The map builder is `experiments/build_affine_reduced_singularity.py`.
The bounded cover and its independent checker are
`cover_affine_singular_reduced.py` and `replay_affine_singular_cover.py`.
The exact-integer refinement is `cover_affine_singular_exact.py`.
Multiplier stages are `separate_affine_singular_boxes.py` and
`separate_affine_boundary_boxes.py`. Outputs and durable instrumented logs
are under `experiments/output/affine-*`. The replay certificate
`certificates/affine-singular-partial-cover-replay-v1.json` explicitly proves
only the partial cover it names.

Completion requires all three necessary-condition cases excluded over the
whole admissible domain, or exact characterization of surviving global
candidates. An unresolved box is not evidence of occurrence. Even complete
affine exclusion would leave the other two weak-output chambers to address
before a universal non-axis singularity theorem could be claimed.
