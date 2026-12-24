# End-to-end completeness audit

Date: 2026-12-06. **Status: completed, with repairs.** This is an analytic
and source-correspondence audit with exact computational checks. It is not
a Lean verification, an exhaustive numerical sweep, or a claim that the
unrestricted non-axis ray projection has been practically executed.

Audited entry points: `solver/mais_classify_v3.py` for point inputs and
`solver/complete_exact_ray_v4.py` for assembled rays. The latter uses
`critical_graph_ray.py`, `critical_minimizer_graph.py`,
`critical_graph_events.py`, `exact_classification_query.py`,
`exact_graph_cells_v2.py`, and `classification_contract.py`.

## Precise completeness claim

For every admissible real triple 0<S<1, I>0, lambda>0, the stated physical
minimum graph is exactly the graph of all global minimizers of PROBLEM.md.
For rational or real-algebraic inputs, the exact procedure terminates in
the ideal exact-arithmetic model and represents the entire minimizing set,
its unique value, physical labels and cardinality. For each fixed algebraic
S,I, the ray procedure returns a finite ordered exact refinement covering
every positive penalty, with the complete fibers at interval interiors and
boundaries, exact event predicates and disappearance threshold.

The refinement is not claimed to be the smallest possible physical phase
decomposition. A retained algebraic cut is not automatically called a
transition, and false exchange/activation flags are not interpreted as a
proof that a degenerate boundary is trivial. All boundary fibers and
left/at/right signatures remain available. This distinction is necessary
for exceptional roots, and is now explicit in the output.

Arbitrary real parameters satisfy the same semialgebraic formulas; there
is no claim of a finite machine encoding for arbitrary transcendental inputs.
Continuous minimizing sets are represented as sets, not enumerated samples.

## 1. Objective and exhaustive feasible charts — verified

Use a=w1^2>0, t=|w1*w2|>0 and sigma=sign(w1*w2) for non-axis points.
The original loss is exactly

    F_S(a,sigma*t,b1) + I*F_S(t^2/a,sigma*t,b2) + 2*lambda*t^2.

For each sign, the six feasible corner-sign codes exhaust the ordering of
the four corners. Their 36 pairs give 72 systems. Closed corner inequalities
include every interface. Multiplication of second-coordinate inequalities
by a preserves their sense because a>0. No denominator is cleared at an
axis: axes are separate.

`completeness-model-correspondence-v1.json` verifies symbolic identities
between the independent truncated-power integral and all 12 scalar chamber
extensions, for symbolic parameters. For all 72 pairs it verifies the
original objective, D=12*a^3*t^5, polynomiality of N=D*loss, and all four
stationary equations. These are identities, not tests at sample parameters.

## 2. Stationary coverage, including boundaries — verified

The same certificate checks the value and all three scalar first derivatives
at each of four possible corner interfaces, for both interference signs.
Thus the assembled objective is C1 on a,t>0. Every interior physical
non-axis global minimizer satisfies the full stationary equations even
when it lies on a chamber boundary. There is no omitted boundary multiplier.

Global existence and the compact optimizer bounds are imported from
`directive-foundations-2026-11-28.md` and its dependencies. This audit does
not replace those accepted analytic proofs with empirical evidence.
The axis theorem gives only (±1,0,0,mu), (0,±1,mu,0), as applicable to the
importance ordering. The zero-weight pair has larger loss. Since mu>0,
the dropped-coordinate bias is unique; no inactive-bias continuum is lost.

## 3. Minimum selection — verified

Let C(x,z) be the 72-system union and A=min(1,I)*v. The formula is

    z<=A AND (z=A OR exists x C(x,z))
         AND NOT exists y,u (C(y,u) AND u<z).

Every candidate value is attained by a feasible original configuration.
Existence and stationary coverage put the actual global value in this
relation. Conversely, any selected value strictly above the global value
would have an excluded lower global candidate (or would exceed A).
Therefore exactly the global value is selected. No assumption that every
stationary point is locally minimizing is used.

For the inverse point backend, all retained roots are feasible physical
configurations with the stated value, and the inverse coverage proof includes
every global non-axis minimizer. Extra nonglobal stationary points therefore
cannot invalidate selection. Its half-open seams and d=1 orientation rule
avoid duplicate counting. The six-chart proof and its nonzero denominators
are recorded in `algorithmic-coverage-audit.md`.

## 4. Entire fibers and physical reconstruction — verified

At the selected value retain the whole feasible relation, not one solver
model. The bounded point-enumeration helper switches to CAD if it has not
proved exhaustion; it does not infer finiteness from a sampling cap.

The physical ray graph uses the disjoint axis sentinels sigma=0,t=0,a=1
and sigma=0,t=0,a=0. For non-axis cells, the map

    (sigma,a,t,b1,b2) -> (sqrt(a),sigma*t/sqrt(a),b1,b2)

is a bijection onto simultaneous-sign orbits. Its simultaneous reversal
is the other configuration. Closed chart overlaps are a union in these
physical coordinates and cannot duplicate an orbit. Axis sentinels supply
two configurations each, hence four at equal importance when axes win.

The complete sparse projection tower and indexed root sections/sectors
define whole fibers. A sector after the parameter coordinates gives positive
fiber dimension and continuum cardinality. A section-only fiber contributes
one orbit per disjoint cell. Repeated polynomial roots are deduplicated by
their real value, not counted with algebraic multiplicity.

The value coordinate is single-valued and must be a section. The new output
contract checks this and exposes an explicit `minimum_loss` root recipe in
every ray phase. A continuous value fiber or an axis continuum is rejected.

## 5. Labels — verified

The physical corner polynomials and a^2-t^2 are projection cuts. Their signs
are constant on each graph cell. Consequently chamber codes and feature
orientation are labels of entire cells. At zero corners '+' is the canonical
label, without duplicating the underlying configuration. Since a,t>0,
a>t is equivalent to w1^2>w2^2; equality is reported explicitly.

For fixed algebraic parameters, the prefix values are retained exactly.
Their coordinates are excluded from fiber-dimension counting. Samples do
not replace root functions over a varying lambda interval. Specializing
those indexed functions at a requested algebraic lambda recovers its exact
value and all finite roots, or the full semialgebraic continuous fiber.

## 6. Events, degeneracies and ordering — verified with repair

The event formulas use globally minimizing configurations throughout.
Their one-sided limit relation has the quantifier order
for every eps>0, there exist a positive neighboring penalty and a winner
within eps of the target. The sign-orbit coordinates are locally equivalent
to physical coordinates at a non-axis target. Semialgebraic curve selection
also interprets these limits as one-sided winning arcs.

Distinct limiting roots determine a non-axis exchange exactly as defined
in `critical_graph_events.py`; corner signs distinguish an interface from
an activation change. Equal selected value with an axis gives coexistence.
An arbitrarily close distinct winner at fixed parameters detects a
nonisolated fiber. Finite heterogeneous phase predicates include pairwise
distinctness and universal exhaustion of the entire non-axis fiber.

All event sets are solved exactly and their algebraic roots are merged with
the winning graph's roots. Each open interval and section receives its own
truth labels. Persistent event intervals are retained. No root is sorted
by a floating-point approximation.

**Finding A (output completeness):** the old description implied that named
event flags sufficed to recognize every transition. A branch merger can
change the number of winners without a distinct-orbit exchange or activation
change. V3/V4 now attach left/at/right multiplicity, label and dimension
signatures at every retained boundary. They explicitly avoid inferring
physical triviality from false named flags. All exact boundary fibers
remain present, including degeneracies outside the usual two named classes.
Adversarial merger, equal-magnitude crossing and continuum-dimension controls
pass in `completeness-contract-v1.json`.

The statement being audited is complete exact root selection and a covering
phase refinement, not a separately enumerated catalogue of every possible
topological singularity. No occurrence of a synthetic exceptional fiber in
MAIS is inferred from its backend test.

## 7. Disappearance and joins — verified

The value is finite and concave in lambda, being the infimum of affine
functions, and hence continuous on positive penalties. Once an axis wins,
it remains optimal at larger penalties. A non-axis configuration tied at a
larger penalty would strictly beat the axis at the smaller one, which is
impossible. The known global axis bound guarantees a nonempty axis tail.

Thus the first axis-winning cell begins exactly at disappearance; positive
disappearance includes the axis at its boundary. If the axis wins throughout
the positive ray, the threshold is zero. The new contract rejects a missing
positive disappearance section, persistent axis/non-axis coexistence on an
interval, or a non-axis winner above disappearance.

Parameter-closure predicates use nearby admissible triples. They therefore
give exact joins to equal importance, participation and zero penalty without
asserting that the positive-penalty stationary theorem applies at lambda=0.
Classification of unregularized minimizers is a different statement.
Direct physical labeling supports all I>0; normalized feature swapping uses
lambda/I and value multiplication by I, as separately checked on the actual
sparse point and its dual.

## 8. Decision completeness and finite termination — verified

For fixed parameters each smooth chamber's critical locus has finitely
many connected C1 semialgebraic cells. The gradient vanishes along their
piecewise C1 paths, so the objective is constant on each. Therefore there
are finitely many critical values even when the stationary locus is infinite.
Strict critical-value descent cannot continue indefinitely. Exclusion of
a chart below a bound remains valid after the bound decreases.

The general graph/event path has finitely many explicit polynomial formulas.
Its full projection includes coefficients and principal subresultants of
the applicable reducta, followed by all real sections and sectors. The
implementation's omitted constant terms, constant-resultant shortcut and
impossible reducta have the justifications in `algorithmic-coverage-audit.md`.
The source correspondence was checked against Definition 2 and Theorem 2
of [Jovanovic and de Moura (2012)](https://dddejan.github.io/papers/jovanovic-ijcar2012.pdf).
Nullified and degree-dropping fibers are retained through coefficient
specialization. Factoring preserves the necessary sign information.

Fresh bound names make prenex conversion valid. Truth is evaluated over all
cells for universal quantifiers and some cell for existential quantifiers.
Partial evaluation exits only for a Boolean value independent of every
remaining variable; the nonempty real quantifier domains preserve that value.
UNKNOWN is never accepted as infeasibility. The exact decision fallback is
separate from the certificate-proposal path.

**Finding B (fallback robustness):** numerical certificate construction can
reject a proposal by assertion, arithmetic/type failure or singular numerical
matrix. `mais_classify_v3.py` routes those failures to the exact backend in
auto mode. The control-flow test deliberately rejects a proposal and verifies
the fallback, and rejects invalid parameter inputs before either solver.
Explicit certificate-only modes remain allowed to decline an input.

Termination here assumes exact arithmetic with unbounded resources and the
documented exact library operations. It is not a bound on practical runtime,
machine memory, disk availability or third-party implementation defects.

## 9. Assembled execution and remaining scope

`completeness-assembled-ray-v1.json` executes the production V4 driver on
S=3/5,I=1/50 using the proved participation-bound reduction. It recovers the
entire positive ray, value 7/3750, both correct axis configurations, threshold
zero, and all twenty event sets empty. This tests actual assembled execution;
it is not an unrestricted non-axis projection benchmark. The global axis
reduction is valid at equality because positive penalty makes every non-axis
tie imply a strict unregularized axis improvement, excluded by the bound.

Together with the parameter-symbolic correspondence checks, the proofs above
establish the end-to-end completeness audit under the stated dependencies.
The remaining separate task is independent reconciliation against the full
collection of established nontrivial model cases and final theorem/export
assembly. The deferred unrestricted anchor benchmark remains in Milestone 7.
Those tasks must not be described as already executed by this audit.
