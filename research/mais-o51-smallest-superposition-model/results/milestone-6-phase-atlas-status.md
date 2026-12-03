# Milestone 6: unequal-importance phase work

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
