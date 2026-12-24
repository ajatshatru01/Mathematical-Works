# Exact classification procedure and implementation audit

Date: 2026-12-06. **Status: implemented construction with focused verified
checks; unverified as the final independently audited model-wide deliverable.**
No full unrestricted non-axis ray run is claimed in this record.

**Audit update:** [end-to-end-completeness-audit.md](end-to-end-completeness-audit.md)
closes the analytic/source-correspondence completeness audit, with repairs
to degenerate-boundary reporting and certificate-failure fallback. Current
audited entry points are `mais_classify_v3.py` and `complete_exact_ray_v4.py`.
Independent model-case reconciliation and final research assembly remain
separate from this completed audit; the implementation history below is retained.

## Statement and parameter representation

For 0<S<1, I>0 and lambda>0, the procedure below specifies the complete
physical minimizing set, its value, activation and feature labels, finite
multiplicity or continuum, and the ordered event sets along a fixed ray.
Inputs to executable selection are rational numbers or integer-polynomial
real-root indices. Arbitrary real parameters have the same polynomial
relations but are not asserted to have finite executable encodings.

Dependencies are the existing global existence/optimizer bounds, exact axis
theorem, C1 chamber matching and exhaustive 72 stationary systems in
`exact-algorithmic-classification.md`. This construction uses both
interference signs and all closed chambers. It does not need a genericity,
nonzero Hessian determinant, orientation or isolated-critical-point assumption.

## Point rule

Use the explicit stationary relation C(x,z), where
x=(sign,a,t,b1,b2), a,t>0, sign in {-1,1}. Its equations are the numerator
and derivative equations of `critical_minimizer_graph.py`. With
A=min(1,I)*((1-S)/3-(1-S)^2/4), select

    z<=A,
    (z=A or exists x C(x,z)),
    not exists y,u (C(y,u) and u<z).

This selects exactly one value. Every candidate is an actual feasible
configuration; every non-axis global minimizer is a candidate, including
activation interfaces by C1 matching. Global existence therefore proves
both directions. A stationary configuration need not be a local minimum;
comparison with all lower feasible stationary values removes that ambiguity.
The finite-critical-value proof permits the implemented strict-descent point
backend and does not enumerate a continuum of stationary configurations.

Recover every root at the selected value. The physical map is
(sqrt(a),sign*t/sqrt(a),b1,b2), with simultaneous weight reversal. It is
injective on sign orbits. Add both first-feature axes when I<=1 and z=A,
and both second-feature axes when I>=1 and z=A, with biases (0,mu) and
(mu,0), respectively. No division at a=0 or t=0 is performed.

`mais_classify_v2.py` integrates point, isolated parameter-root and proposed
event inputs, including a participating sparse frontend. The sparse
frontend uses the proved full-ray localization/strict quotient concavity,
then independently proves existence of its proposed physical subaxis root
by exact contraction. Its floating-point proposal has no certification role.
The general inverse backend remains the fallback; a failed frontend is
not an infeasibility decision.

## Whole fibers and self-contained ray cells

`critical_graph_ray.py` adds the two optimal axis families as disjoint
sentinels (sign=0,t=0,a=1 or a=0) to the exact minimum graph. It projects
in the order lambda, value, sign, a, t, b1, b2 after any fixed algebraic
coefficient prefix. All physical corner polynomials and a^2-t^2 are included
as label cuts. Zero corners receive the '+' label. Closed stationary-chart
overlaps cannot duplicate a root because the graph is a union in physical
coordinates, not a sum of chart root counts.

`exact_graph_cells_v2.py` retains the entire projection tower as sparse
rational polynomial records, the fixed algebraic prefix, every free cell's
root indices and section flags, and its exact truth value. A sample is only
a representative; the root indices over parent cells define the whole set.
Consequently singular sections, merged roots and positive-dimensional fibers
are retained rather than omitted by a nonsingular-root routine.

At a fixed lambda base cell, a winning graph cell contributes one sign
orbit precisely when every later coordinate is a section. If a later
coordinate is a sector, that fiber has positive semialgebraic dimension
and continuum cardinality. Count disjoint zero-dimensional cells, double
non-axis counts for simultaneous signs, and add the axis configurations.
The value coordinate must be single-valued by the point rule. Feature and
chamber labels are constant on each cell because their defining polynomials
were included in the projection.

The early evaluator returns true or false only when the partially assigned
Boolean matrix is independent of the remaining variables. Quantifying a
constant over the nonempty real field preserves it. An unresolved atom is
retained as unknown. This optimization is logically separate from projection
correctness and does not interpret solver silence as a negative result.

## Event definitions, ordering and boundary joins

`critical_graph_events.py` uses the same global winner relation, with fresh
quantified names throughout. For an orbit x at penalty l, the left or right
limit condition is explicitly

    for every eps>0, there exist lp,value,y such that
    lp>0, 0<side*(lp-l)<eps, ||y-x||^2<eps^2,
    and y is globally minimizing at lp.

Optional corner signs constrain that same neighboring winner. This is a
Euclidean one-sided closure condition, not an extrapolation from samples.

* A tie has distinct physical non-axis roots at the selected global value.
* An exchange has a left-only limiting winner and a distinct right-only
  limiting winner at the same selected value.
* An interface is a global winner with a zero physical corner.
* A chamber-change predicate requires a common limiting winner with opposite
  one-sided corner labels. An interface alone does not prove such a change.
* Coexistence means the selected value equals A and has a non-axis winner.
* A nonisolated fiber has a global winner with arbitrarily close distinct
  winners at the same parameters. For a semialgebraic fiber this is equivalent
  to positive dimension; it does not assert that such fibers occur in MAIS.

Finite phase membership permits heterogeneous labels: existentially specify
n distinct labeled physical winners, and universally require every non-axis
winner at the minimum value to be one of them. The axis flag specifies
z=A versus z<A. The n=0 case correctly excludes every non-axis winner.
The parameter closure of this exact predicate uses arbitrarily close
admissible triples. It defines joins to I=1 and lambda=0 without assuming
that a positive-penalty theorem is valid at zero penalty. A parameter closure
does not by itself classify minimizers of the unregularized objective.

`exact_classification_query.py` executes these definitions and threshold
selection, recording both the input labels and the full root-cell witness.
`complete_exact_ray_v2.py` computes the physical graph and all event sets,
then merges their univariate projection roots using exact algebraic order.
Intervals where an event persists are retained, as are isolated event
points. A projection cut with all event flags false is a refinement, not
an invented transition. Each refined interval inherits the original exact
winning-fiber recipes and multiplicities.

The first axis-winning cell starts at disappearance. The minimum value is
continuous on positive penalties (finite concave value function), and an
axis winner remains optimal at larger penalties because every non-axis
penalty slope is positive. Thus an interior disappearance point includes
the axes. If axes win on the entire positive ray, the threshold is zero.
The independent threshold predicate gives the same supremum of the
strictly subaxis region. This also handles disappearance without a finite
non-axis co-winner.

Feature swapping either uses the procedure directly at the original I or
normalizes to (S,1/I,lambda/I), multiplies the value by I and restores feature
labels. The sparse participating point and its dual were checked against
the original loss, not just against each other's stored labels.

## Finiteness and limits of the evidence

There are 72 finite polynomial candidate systems, a finite critical-value
set at each fixed input, and finitely many polynomial event/closure formulas.
Full projection/lifting and exact root isolation give finite decompositions
for algebraic inputs under the projection correspondence audited in
`algorithmic-coverage-audit.md`. All boundary cells are retained. The finite
proof does not supply a useful runtime bound for unrestricted projections.

Focused certificates:

* `participating-sparse-output-v1.json`: actual sparse non-axis point and
  dual, original objective correspondence, displaced-root rejection.
* `exact-graph-exceptional-fibers-v1.json`: merged, repeated, degree-dropping
  and continuous synthetic fibers; missing projection rejection.
* `exact-event-components-v1.json`: exact one-sided limits, tie, false finite
  count rejection, isolated-fiber and alternating-quantifier controls.
* `physical-ray-output-controls-v1.json`: actual equal-importance axis ray
  under the axis-bound theorem, algebraic coefficient prefix, and independent
  original-objective/derivative identities in mixed and affine charts.
* `exact-event-ordering-v2.json`: exact rational/algebraic ordering,
  persistent event intervals, and rejection of an incomplete ray.
* `exceptional-event-labels-v1.json`: activation-change and wrong-corner
  controls, a continuous synthetic winning fiber, and a zero-penalty finite
  phase closure. All four passed; they do not assert model occurrence.

Earlier fresh unequal tie/interface certificates and independent coexistence
replay remain in `unified-validation-summary-v1.json`. Their scope is not
silently expanded to an unrestricted ray computation.

Two combined synthetic exchange runs were stopped after focused component
checks passed, under the user's instruction to keep relevant processes and
focused tests. Their logs and stop records remain. Neither is a successful
combined projection certificate. `complete_exact_ray.py` is superseded by
v2, which fixes an instrumentation keyword collision before any full run.

**Remaining validation gate:** the complete assembled unrestricted non-axis
ray path has not been executed end to end. Its source-to-theorem completeness
audit is now closed by the superseding audit record; independent full-model
case reconciliation and final research assembly remain. Milestone 6 is not
declared complete by this update. The deferred anchor projection benchmark
has not been restarted, and no numerical phase table or invented exceptional
occurrence is substituted for an unexecuted validation run.
