# Milestone 6: unequal-importance phase work

**Superseding algorithmic directive, 2026-12-06.** The completion target is
now an explicit exact algorithmic classification; manual enumeration of all
parameter cells is optional. See `exact-algorithmic-classification.md` for
the current implementation, proved reductions and remaining gates, and
`algorithmic-coverage-audit.md` for the candidate-coverage and lifting
argument. Fresh point certificates and exact event-root transport have
passed. The self-contained general ray/event implementation and focused
exceptional-fiber, ordering, closure and participating-sparse checks are now
recorded in `exact-classification-procedure.md`. The assembled unrestricted
non-axis ray execution and final model-wide reconciliation remain unverified.
The end-to-end completeness audit is now closed with repairs; see
`end-to-end-completeness-audit.md`. This closes the source-to-theorem audit,
not the separate reconciliation and final research-assembly tasks.
The stopped unrestricted anchor benchmarks did not produce a result
and are not prerequisites for this work. Historical structural progress
below remains evidence, not the current list of required computations.

**Superseding structural directive, 2026-12-04.** The accepted anchor ray,
its dual and qualitative open neighborhood are the starting results.
Unrestricted anchor-ray projection is deferred to the Milestone 7 audit;
it is not a prerequisite for Milestone 6 mathematical progress. The earlier
execution notes below are historical. No projection benchmark is currently
being advanced as a Milestone 6 obligation.

The neighborhood is now quantified: the closed rectangle
|S-3/5|<=10^-7, |I-9/10|<=10^-7 has the complete anchor phase pattern,
certified by all 27 ray panels and 2,248 exclusion leaves. The original
radius 10^-20 replay took about 70 minutes; retaining the favorable Hessian
quadratic term and using exact polynomial evaluation enlarged the radius by
10^9, with a complete 14-minute replay. See `milestone-6-parameter-rectangle.md`.
The latest local parameter-derivative bounds give the stated radius 10^-7;
that complete run took about 69 minutes. Final independent audit is pending.

Two new exact sign certificates select feature 1 as stronger on both local
branches near the upper equal-importance exchange. Together with the
established positive Hessians, global exhaustion and interference ordering,
they prove local internal exchanges persist for I<1, with counts 2/4/2
across the exchange. See `milestone-6-local-exchange-unfolding.md` for the
proof and its unquantified neighborhood. That result now includes the local
meeting curve with disappearance, transition ordering on both sides, and
the six-configuration unequal triple point, recovering the ten-configuration
equal-importance endpoint.

Two independent exact local global certificates are now complete:
`milestone-6-explicit-internal-exchange.md` fixes S=0.76339,I=0.99999999 and
certifies an internal orbit exchange with 5,119 exclusion leaves;
`milestone-6-explicit-activation-transition.md` fixes S=0.3,I=0.99999 and
certifies a chamber crossing with 269 leaves. Both prove exact root
existence, all-winner localization, curvature, and crossing direction, and
reject false root and axis-optimality claims. These are local certificates;
the entire rays away from the transitions remain open. Both rays now also
have exact disappearance certificates: the exchange ray has four-way
coexistence, whereas the activation ray disappears continuously with only
two axes at threshold. For the latter, a separate 24-leaf certificate gives
unique affine-weak stationary continuation to the axis in its stated ratio
window, with strictly decreasing stationary penalty and increasing
interference. Separate complete global comparisons now close both upper
ray intervals: 14,649 leaves join the internal exchange to disappearance,
and 626 leaves join the activation band to continuous disappearance.
Both examples are classified from their transition neighborhoods to infinity.
The activation example now additionally has a complete positive-penalty
ray certificate: `unequal-low-complete-ray-v6.json`, with 56 panels and
24,967 exclusion leaves closing the lower interval. Its sequence includes
one internal exchange, one activation transition and continuous disappearance.
The activation example now also has a certified lower internal exchange near
lambda=0.000604922947263232847: two common-chamber orbits, first feature
stronger, with exactly 2/4/2 configurations across a width-2e-10 band. Its
7,370-leaf certificate rejects false root and false axis claims. Full coverage
between zero, this band and the activation band is now certified by v6;
the first continuation attempt failed while proposing a losing branch at zero.
The revised checker retains only globally competitive branches away from the
exchange. This computational failure does not establish a stationary fold.
A general analytical feature-orientation
bound is recorded in `milestone-6-orientation-bound.md`. Global normalized-domain
coverage and the remaining boundary joins remain open.

The lower equal-importance meeting of exchange and weak activation now also
has a local unequal continuation theorem. An exact five-variable contraction,
positive full shape Hessians, strict interference order and oriented value
comparison certify the seed near S=0.3441188869672501. A local meeting curve
separates exchange-before-activation from activation-before-exchange, with
four unequal configurations at their coincidence (six at equal importance).
See `milestone-6-local-activation-exchange-unfolding.md`. Its neighborhood
size is unquantified; this does not supply exhaustive domain coverage.

**Sparse full-ray region, 2026-12-05.** Every ray with 0<q=1-S<=2^-60
and 0<I<=q is now classified, including participation and disappearance.
The cutoff lies between .4267*q and .427*q. At or below it all positive
penalties have two first-feature axes. Above it one first-feature-strong
(++-+,++--) orbit wins until disappearance, where it coexists with the
axes (four configurations), followed by two axes. There is no internal
transition in this region. Global interference localization and a strictly
concave quotient prove full-ray uniqueness. See
`milestone-6-sparse-complete-region.md` and its two exact certificates.
The argument supplies a reusable reduction from quotient concavity to
competitive stationary-branch uniqueness, including absence of penalty folds.

`milestone-6-general-boundary-controls.md` adds a uniform importance
Lipschitz bound for disappearance, strict threshold ordering toward I=1,
and the exact first-order selection rule for limits of unequal winners
at equal importance. These are general boundary constraints, not a
classification of unresolved interior regions. Milestone 6 remains open
outside the union of the certified regions and local neighborhoods.

The lower change from discontinuous to continuous disappearance now has
a local unequal global theorem as well. Near (S0,1), the exact curve
I=I_cubic(S) is the actual disappearance-type boundary. Below this curve
the normalized threshold has one non-axis orbit plus two axes; at and
above it disappearance is continuous with axes only at threshold. The
terminal non-axis phase is (++-+,++++) with feature 1 stronger. Exact
transversality and quartic signs were replayed, but the neighborhood size
is unquantified. See `milestone-6-local-tricritical-unfolding.md`.

The lower disappearance crossing near (Sx,1) also has a local unequal
continuation: C=max(Cs,u), with a unique meeting curve Cs=u. On the
continuous side the internal exchange obeys T<Cs<u; on the discontinuous
side there is no local terminal exchange. The finite common orbit and
two axes coexist at the meeting itself. The exact seed and its Hessian
and crossing signs have been replayed. See
`milestone-6-local-lower-disappearance-join.md`; its neighborhood remains
unquantified and lower-penalty phases outside it are not classified.
The local ordering now has an analytic quantitative refinement:
Cs-T=(u-Cs)^3 K with K>0 analytic and meeting value
16/(27*c3^2*t_s^2). Thus the exchange has cubic contact with the finite
orbit's axis-tie surface. This follows from the axis value expansion
and the nonzero finite-orbit penalty derivative; it does not enlarge
the certified parameter neighborhood.

**Local zero-penalty joins, 2026-12-05.** The zero-penalty exhaustion
audit now extends the low-sparsity exclusions to all minimizers near S1
and S2, not just limits of positive-penalty winners. A direct U=0 replay
passed 8,581 leaves. At S1 an exact nondegenerate seed and matching replay
give an unequal activation surface, one first-feature-strong orbit and
two configurations on both sides of its chamber interface. At S2 an
exact seed and two different Hessian calculations give a local exchange
surface T(S,I), with T_S,T_I>0 and zero curve S=Z(I), Z'(1)<0.
The unequal exchange counts are 2/4/2; the curve's zero-penalty tie has
four configurations, recovering six at equal importance. See
`milestone-6-zero-penalty-boundary-audit.md`,
`milestone-6-local-zero-activation-unfolding.md` and
`milestone-6-local-zero-exchange-unfolding.md`.
Neighborhood sizes remain unquantified and final independent audit is
pending. Global normalized-domain exhaustion and joins away from the
certified local neighborhoods remain open; these results do not complete M6.

**Historical unrestricted projection status: stopped at the user's request.** The instrumented
projection was stopped while computing resultant operation 557 in the first
chamber. Its logs are preserved; no completed ray is claimed. Work now focuses
on fast exact preflight tests, without restarting the full projection.

The first optimization is verified by `check_chamber_feasibility.py`: with
r,h1,h2>0, a pair of `++--` outputs would require A=1-h1-r>0 and
B=r*(1-h2)-1>0. But r*A+B=-(r-1)^2-r*(h1+h2)<0. The selector now removes
this impossible pair before moment construction. All other generated charts
are unchanged. The test independently checks all nine corner-code pairs with
exact nonlinear real arithmetic, includes feasible neighboring chambers and
the degenerate closed boundary as negative controls, and compares pruned and
unpruned chart generation for threshold/ray/point modes. It passes in about
five seconds, without invoking projection. This saves known unnecessary work;
it is not a runtime guarantee for the remaining seven charts.

**Instrumentation update, 2026-12-03.** At the user's request the silent ray
run was stopped and restarted through `solver/run_instrumented.py`. The new
run has no imposed timeout. `events.jsonl` records chamber/projection stages,
polynomial-pair counts, individual resultant/factorization/determinant calls,
root isolation, and resolved ray cells. An independent supervisor writes
elapsed time, CPU seconds/utilization, current and peak resident memory to
`stats.jsonl` every 30 seconds. It identifies the actual computation PID,
including when a Windows virtualenv launcher spawns a separate interpreter.
Results, errors, launch metadata and eventual completion/exit status have
separate files. These diagnostics do not establish mathematical progress as
a percentage or supply an ETA. The selector, event-cell, and phase-label
controls passed after instrumentation; a supervised phase-label replay
verified live CPU/memory sampling and symbolic event emission. The active
logs are under `experiments/output/ray-instrumented-20261203/` (local, ignored).
This restart does not change the mathematical verification status below.

**Status: partly verified; milestone remains open.** The complete ray at
(S,I)=(3/5,9/10), its dual, and persistence on an unspecified open parameter
neighborhood are proved in `milestone-6-unequal-three-fifths-ray.md`. The
general phase/event code below is executable and has exact controls, but a
full unrestricted unequal-importance ray has not yet been returned by the
general projection for comparison. No full normalized phase-region table,
transition ordering, or boundary-incidence classification is claimed here.

## What the labelled atlas adds

`solver/unequal_phase_atlas.py` groups the general selector's output by
cylindrical (S,I) cells and orders its penalty cells. Each winning shape fiber
now records its stronger original feature, its activation chambers, exact
zero corners, dimension, sign-orbit count, and minimum loss. Section outputs
include their defining projection equations and ordered root indices.

The projection explicitly includes r-1, where r=|w1/w2| in the unit-interference
coordinates. This is essential: a sample's magnitude ordering alone does not
label an entire cell unless that comparison is sign invariant. Physical
feature labels, corner arrays, and loss rescaling are restored for I>1.
The old `codes` field remains in normalized chart order; `physical_codes`
is in the original order when a swap occurs. The atlas uses the latter.

Use exact rationals, real-algebraic inputs, or `vary`:

    python solver/unequal_phase_atlas.py 3/5 1/50
    python solver/unequal_phase_atlas.py 3/5 9/10
    python solver/unequal_phase_atlas.py vary vary

The first is an unrestricted certified axis-only ray using the established
strict participation bound. The second was attempted in this session but
interrupted before any cell was returned; no exact wall-clock benchmark was
recorded. The last is the parametric specification, not a claim that the full
projection has been run. An extra projection section is not automatically a
physical transition. The wrapper deliberately retains such sections.

## Exact transition equations and selection conditions

For the eight retained chamber pairs use the Milestone 5 definitions
A_c(x), B_c(x), D=(1+I)q/3-Iv, x=(r,h1,h2), and

    P_c(x,u,lambda)=numerator(B_c(x)^2-u*(A_c(x)+2*lambda)),

with its positive denominator and the existing disjoint chamber inequalities
F_c(x). Define the finite polynomial predicate

    Win(x,u) := u>=D
       and OR_c [F_c(x) and P_c(x,u,lambda)=0]
       and NOT EXISTS y: OR_c [F_c(y) and P_c(y,u,lambda)>0].

The feasibility predicates include B>0. By scale elimination and global
existence this gives exactly all non-axis winners, not all stationary points.
For subthreshold events add u>D. Thus the equation and root-selection rule
for a two-orbit tie is

    EXISTS x,z,u: Win(x,u), F_c(z), P_c(z,u,lambda)=0,
                  ||x-z||^2>0, u>D,

with a disjunction over c for z. The four possible activation-interface
equations, after multiplying by positive r when needed, are

    h1-1=0, h1+r-1=0, h2-1=0, r*(h2-1)+1=0.

An interface event additionally requires Win and u>D. These exact equations
with global selection exclude spurious stationary crossings. They still
describe ties or interfaces, which need not themselves be transitions.

For the distinction define E_-(x) (respectively E_+(x)) by the polynomial
first-order statement

    for every epsilon>0 there exist lambda',y,u' such that
      0<lambda', 0<lambda-lambda'<epsilon   [or 0<lambda'-lambda<epsilon],
      ||y-x||^2<epsilon^2, Win_at_lambda'(y,u').

At a fixed interior subthreshold parameter, the winning configurations are
compact uniformly in a neighborhood and are bounded away from the axes.
Consequently these predicates describe exactly their one-sided limit sets in
shape coordinates. There is a genuine replacement of distinct orbits if

    EXISTS x,z,u: Win(x,u), Win(z,u), x!=z,
      E_-(x), NOT E_+(x), E_+(z), NOT E_-(z), u>D.

The implementation uses the shared maximizing gain to avoid duplicating the
second global comparison. Coexisting orbits that persist on both sides are
ties but do not satisfy this replacement test. Exceptional additions,
disappearances, or merged branches require retaining the complete one-sided
sets, rather than calling every tie a two-branch exchange.

For a chamber change use a single limiting x, an interface equation, and
one-sided E predicates with different signs of that corner. Zero is assigned
to the plus chamber, matching the selector. This distinguishes a crossing
from a tangential touch. It also retains changes into a branch lying on an
interface. There is no division by an uncertain derivative or assumption
of simple roots in these definitions.

`solver/unequal_phase_events.py` implements these predicates. Its
`--formula` option emits their polynomial first-order data; otherwise it
passes them to `exact_event_cells.py`. The latter uses the existing full
coefficient/subresultant projection and exact root lifting. Freshly named
quantifiers can be put into prenex form because the real domain is nonempty;
all atomic signs are constant on the resulting cells. Existential and
universal quantifiers are then evaluated by finite disjunctions and
conjunctions over the lifted cells. This is a finite exact procedure, including
nullification and repeated roots, although its cost can be prohibitive.
Constant facts and existential linear equalities are eliminated only by exact
substitution with nonzero constant leading coefficient. Opposite weak
inequalities are replaced by their equivalent equality. Invalid variable
capture is rejected.

The event CLI allows fixed algebraic parameters or free parameters. For
example, from the problem folder:

    python solver/unequal_phase_events.py tie --S 3/5 --I 9/10 --formula
    python solver/unequal_phase_events.py chamber-change --corner 3 --formula

These commands emit specifications; emitting a formula does not certify its
truth or nonemptiness. For fixed S,I, resolved event cells are ordered by their
lambda root indices. To obtain a normalized phase-region classification, the
event cells and labelled winner atlas must be reconciled on a common base.
That unrestricted computation and its independent verification remain open.

## Boundary joins and their current limits

The event module also expresses a phase with an exact finite number of
sign orbits sharing specified magnitude/chamber labels. It quantifies that
many distinct winning shapes and excludes any additional shape at the same
gain. `closure-phase` expresses its ordinary Euclidean closure in (S,I,lambda)
using the same epsilon predicate. It is a test for whether a specified phase
approaches a boundary point, not a proof that any particular join occurs.
Heterogeneous winning collections and positive-dimensional fibers are retained
by the atlas; the homogeneous finite-count CLI is not their substitute.

The appropriate boundary conditions are I=1 for the equal-importance diagram,
lambda=0 and I=I_*(S) for participation, and lambda=C(S,I) for disappearance,
where I_* and C use the prior exact selectors. A limiting unequal-importance
winner must be compared against the complete boundary fiber. One cannot assume
that every equal-importance co-winner is approached from I<1. Likewise an
unattained axis limit at disappearance is not a missing finite shape cell.
The new closure mechanism has not yet resolved all these incidences.

For I>1 use I'=1/I, lambda'=lambda/I. Exchange weight and bias coordinates,
multiply the optimum value and the threshold penalty by I, and retain original
feature labels. This exactly transfers any normalized result. It gives a
complete dual of the newly certified ray at I=10/9; it does not fill gaps in
the normalized domain.

## Checks and next obstruction

The following exact controls passed in the existing `.venv` environment:

* `check_disappearance_selector.py`: the prior restricted physical scale
  family, axis tie, nullification, degree loss, flat fibers, and false bound.
* `check_unequal_phase_labels.py`: direct integration on a physical restricted
  family at an activation interface; magnitude ordering, objective value,
  feature-swap rescaling, root-section equations, and an unrestricted small-I
  axis ray.
* `check_exact_event_cells.py`: alternating quantifiers, impossible claims,
  a true corner crossing versus tangency, and variable-capture rejection.
* `check_unequal_event_predicates.py`: a physical restricted-family phase,
  rejection of wrong multiplicity and orientation, its interface, and no tie.
* `check_unequal_three_fifths_ray.py`: the separate unrestricted whole-ray
  certificate, 27 panels and 2,065 exclusion leaves, including false-claim
  rejection and independent integration.

Restricted-family controls are not unrestricted full-ray selector outputs.
No second proof has been manufactured by routing the general ray command to
the new certificate. The independent Milestone 7 comparison therefore remains
open. For Milestone 6 the decisive next work is a practical reduced projection
or a certified continuation atlas that resolves nontrivial parameter regions,
followed by event selection and boundary joins. Repeating the same unpruned
projection without a new reduction is not the next step.
