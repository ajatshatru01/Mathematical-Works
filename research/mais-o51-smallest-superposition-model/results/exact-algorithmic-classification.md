# Exact algorithmic classification: construction and verification record

Date: 2026-12-06. Status: **unverified as a completed research deliverable**.
The current implemented procedure, scoped proof and focused validation
are consolidated in [exact-classification-procedure.md](exact-classification-procedure.md).
The finite-critical-value argument below is a proof, not a numerical
conjecture. Its implementation, complete phase extraction, and independent
model-wide validation have separate obligations listed at the end. This
document does not declare Milestone 6 complete.

## Contract and dependencies

For every real `0<S<1, I>0, lambda>0`, determine the minimum of the original
expected loss and its entire minimizing set. Executable exact inputs are
rationals or real algebraic numbers represented by an integer polynomial
and an ordered real-root index. An arbitrary real input has the same
semialgebraic characterization; it is not assumed to have a finite machine
encoding. Floating-point approximations are not exact input encodings.

The physical output is all `(w1,w2,b1,b2)`, not merely a stationary sample.
At a non-axis point take `w1=sqrt(a)>0`, `w2=sigma*t/sqrt(a)`, with
`a,t>0`, `sigma in {-1,1}`; also include simultaneous weight reversal.
This representation is one-to-one on sign orbits. Axis winners have weights
`(+/-1,0)` and biases `(0,mu)` if `I<=1`, or weights `(0,+/-1)` and biases
`(mu,0)` if `I>=1`, whenever their value equals the global value. At `I=1`
both pairs are included. No inactive-bias continuum exists on these optimal
axes: the dropped prediction is the strictly positive constant `mu`.

Dependencies: the global existence theorem and compact optimizer bounds
recorded in `directive-foundations-2026-11-28.md`; the axis calculation in
`partial-solution.md`; and the exact chamber integral and first-derivative
matching in `exhaustive-algebraic-reduction.md`. The conservative procedure
below does not depend on conjectured orientation, isolated stationary
points, strict Hessians, or generic parameters.

## Explicit candidate systems

Use the truncated-power scalar integral in
`experiments/algebraic_candidates.py`, with corners
`(b,alpha+b,z+b,alpha+z+b)`. For positive interference use the six closed
codes `----, ---+, --++, -+-+, -+++, ++++`; for negative interference use
`----, -+--, -+-+, ++--, ++-+, ++++`. Each of the 72 code pairs supplies

```
D = 12*a^3*t^5 > 0
N = D*(F_S(a,sigma*t,b1) + I*F_S(t^2/a,sigma*t,b2)
       + 2*lambda*t^2)
a*N_a - 3*N = 0
t*N_t - 5*N = 0
N_b1 = N_b2 = 0
N - z*D = 0.
```

Include all corner inequalities and `a,t>0`. The generator clears the
second feature's corner denominators only by multiplying by positive `a`.
All coefficients are explicit rational polynomials in the parameters.
Closed chambers overlap, but the candidate relation is a union of physical
points, not a sum of chamber counts. An interface is not counted twice.

These are full stationary equations, including at activation interfaces:
the expected objective is C1 at every non-axis point, and adjoining chamber
extensions have the same first derivatives. Thus no boundary KKT multiplier
is required there. Axis points are treated separately, not by division at
`a=0` or `t=0`.

Write `C_p(x,z)` for this explicit union, and `A=min(1,I)*v`.
The complete minimum-value relation is

```
M_p(z) <=> z<=A
           and (z=A or exists x C_p(x,z))
           and not exists y,u (C_p(y,u) and u<z).
```

The non-axis minimizing set is `C_p(x,z) and M_p(z)`, followed by the
weight reconstruction above. `solver/critical_minimizer_graph.py` implements
these formulas, including both interference signs and all 72 systems.
Its `--emit` option explicitly reports that no root selection was executed;
`--solve` runs exact root-cell selection and emits resolved cells.

## Why the minimum search is finite

Fix the parameters. For each chamber the rational function `N/D` is smooth
on the open domain `a,t>0`. Its critical locus is semialgebraic. Decompose
that locus into finitely many connected C1 semialgebraic cells. On each cell
the differential of `N/D` is zero, so its value is constant: connect points
by a piecewise C1 path in the cell and apply the chain rule. Consequently
there are only finitely many critical values. Restricting to feasible
chambers cannot add values. This argument permits positive-dimensional
critical loci and does not assume finitely many stationary points.

Start `best=A`. For each of the finitely many charts, decide whether its
feasible critical locus contains a point with value strictly below `best`.
If yes, take an exact algebraic witness, replace `best` by its value, and
repeat on that chart. If no, advance to the next chart. Every successful
step consumes a distinct member of the finite critical-value set. After a
chart is excluded below a bound, decreasing the bound preserves its
exclusion. Therefore the procedure terminates after finitely many exact
decisions. There is no claim that this number or the cost per decision is
small.

Every returned critical value is attained by a physical configuration.
Conversely, existence gives a global minimizer, either an optimal axis or
one of these stationary points. The final value is therefore exactly the
global minimum. This proves soundness and completeness of the value rule.

The decision primitive is polynomial real feasibility with algebraic
coefficients. `exact_real_decision.py` uses QF_NRA and has a full CAD fallback
for `unknown`; an unknown answer is never treated as an exclusion. The
algorithmic termination theorem is about exact arithmetic with unbounded
resources, not a promise that every installed solver call finishes quickly.
The primary NLSAT reference is Jovanovic and de Moura,
[Solving Non-Linear Arithmetic](https://dddejan.github.io/papers/jovanovic-ijcar2012.pdf),
IJCAR 2012. Its decision procedure is distinct from the model-specific
finite descent proved here.

## Entire fibers and multiplicities

At the selected value retain **all** feasible roots. A finite number of
model samples is insufficient. The implemented geometry helper first
enumerates at most eight distinct exact algebraic points. An UNSAT answer
after blocking them certifies that the list is exhaustive. Otherwise it
switches to full sign-invariant CAD, storing the projection polynomials,
fixed algebraic coefficient prefix, and ordered root indices over each
parent cell. It never continues an unbounded point-enumeration loop.

A zero-dimensional fiber is a finite list of sections. Any positive-
dimensional real semialgebraic fiber has continuum cardinality; report its
cells and reconstruction map, not a fabricated finite count. Canonical
physical coordinates or disjoint ordered charts prevent duplicate chamber
counts. Every non-axis orbit contributes two configurations. Include the
two or four axes exactly when the selected value is `A`.

The v2 controls test two isolated roots, a repeated root, a finite set larger
than the enumeration cap, an algebraic coefficient, a nullified polynomial,
and a continuous fiber. They also reject false feasible-set claims. These
are backend controls, not a proof that continuous global minimizing fibers
actually occur in MAIS-O51.

## Reduced inverse map and practical certificates

The conservative 72-chart relation remains available as a completeness
specification. The fast point implementation uses the established opposite-
sign, positive-bias, negative-signal-derivative, and chamber reductions.
In strong/weak magnitude order put `a=rho`, `c=rho*d^2`, `t=rho*d`,
`0<d<=1`. The strong chamber is `++-+`, with bias `rho*d*f`, `0<f<1`.
The weak chamber and bias are

* `++--`: `rho*d*(1-d)*g`, `0<g<1`, `d<1`;
* `++-+`: `rho*d*(1-d+d*g)`, `0<=g<1`;
* `++++`: `mu*(1-rho*d^2+rho*d)`, with bias at least `t`.

Interfaces are assigned to the following chamber. Both feature orientations
are retained; equality `d=1` is assigned to orientation zero only. This is
a bookkeeping convention, not an assertion that unequal importance can
have an equal-magnitude winner.

With normalized weak importance `w` and penalty `L`, write the objective as
`K-2*rho*(B1+w*B2)+rho^2*(A1+w*A2+2*L*d^2)`.
The exact moment generator defines `D=M1_b`, `N=2*B1_b`,
`Us=N*M1_a-2*D*B1_a`, `Uw=N*M2_a-2*D*B2_a`, and
`E=N*D2-D*N2`. At every global non-axis winner, the inherited scalar
theorems give `D,N>0` and `Us,Uw<0`. The inverse relations are

```
rho = N/D
w = Us/(d^2*Uw)
L = [D*(B1+w*B2)-N*(A1+w*A2)]/(2*N*d^2)
value_normalized = K-N*(B1+w*B2)/D.
```

For the finite weak chambers also require `E=0`. In the affine chamber
the weak bias has already been eliminated. The exact radial identity in
`unequal-stationary-maps-factored-v1.json`, together with the bias and scale
equations, proves the remaining shape derivative vanishes. All divisions
above have nonzero denominators at every global winner.

If feature 1 is stronger, `(w,L)=(I,lambda)` and the value multiplier is one.
If feature 2 is stronger, `(w,L)=(1/I,lambda/I)` and the value multiplier is
`I`. The swap test is `(I-1)*(F2-F1)<=0`, not an inequality independent of
importance. V1 incorrectly extended its normalized swap test to `I>=1`;
V2 corrects it in both point backends. Previously generated normalized
`I<1` certificates are unaffected. V1 is retained for provenance and the
running normalized benchmarks; use V2 for new general inputs.

Fresh rational-point certificates propose a box numerically, prove a unique
stationary root by exact contraction, then exclude every other candidate
in all six oriented charts using rational Bernstein bounds. Existence plus
this exclusion proves global optimality; the numerical root is not the
proof. A failed box or depth-limited cover is unresolved and falls back to
the exact procedure. This fast path need not handle ties or singular roots.

## Phase and transition extraction

The minimum graph and the full winner graph are explicit semialgebraic
relations. Apply the specified coefficient/subresultant projection and
ordered-real-root lifting with parameters first. Retain truth-labelled
cells of the winner graph, not only values at sample points. Each parameter
cell then carries the complete fiber and reconstruction. Refine by all
physical corner signs and `a-t` to read chamber and stronger-feature labels.
Count zero-dimensional fibers and retain positive-dimensional cells as
above. The same construction applies with `S,I` fixed, yielding finitely
many **ordered** penalty cells. Extra projection cuts are not automatically
physical transitions.

To distinguish an exchange from a chamber change, test one-sided closures
of the physical winner graph at each candidate penalty cut. A continuation
through a common limiting orbit with a changing corner sign is an activation
change. Distinct one-sided limiting orbits whose global membership changes
give an orbit exchange. At an exceptional cut retain the full fiber and all
one-sided incidences; do not force it into a generic two-branch label.
Closures are exact polynomial formulas using `forall epsilon>0, exists`
nearby point and squared-distance bounds. The existing
`unequal_phase_events.py` implements these tests on its stated normalized
domain. A complete unified output for all exceptional cases still needs
integration and validation; the all-chamber graph alone does not label them.

For disappearance, define `B(S,I,l)` by the existence of a feasible critical
value below `A` at `l>0`. This is equivalent to strict axis defeat, by global
existence and the critical-value theorem. Since every non-axis objective is
strictly increasing in `l`, the set of such penalties is an initial
interval, possibly empty. Its finite supremum is `C`. The implemented
threshold formula asserts no `B` above `C`, and either `C=0` or penalties
with `B` approach `C` from below. This also distinguishes a zero threshold
without incorrectly requiring a positive-penalty equality root. The fiber
at positive `C` determines coexistence versus continuous disappearance.
Participation is the boundary in `I` of `exists l>0 B(S,I,l)`.

Joining to `I=1`, participation, and `lambda=0` uses closures of the
parameter-labelled winner graph. A closure at `lambda=0` describes limits
of positive-penalty winners, not automatically every unregularized winner.
The positive-penalty structural exclusions must not be reused at zero
without their separate hypotheses. Feature duality is exactly
`(S,I,lambda)->(S,1/I,lambda/I)`, multiplying the value and threshold by
`I` on return and swapping physical coordinate labels.

## Evidence and remaining gates

**Fresh global event checks completed, 2026-12-06.** The parameterized
`solver/certified_event_v2.py` freshly certifies the low-ray exchange
(486 leaves, 59.1 seconds) and activation interface (175 leaves,
26.3 seconds). Only rational root proposals are supplied; no prior global
exclusion or winner count is accepted as input. The runs prove exact event
roots, stationary uniqueness, compact bounds, all-six-chart competitor
exclusion, multiplicities and local crossing directions. See
`fresh-global-event-certification.md`. This supersedes the earlier statement
that fresh global comparison at these events was still missing. Singular
events, uniform event-input integration, full-ray comparison and final
independent model-wide validation remain distinct open obligations.

**Complete output integration on the established low ray.**
`certified-ray-output.md` and `certificates/certified-low-ray-output-v2.json`
now provide the seven ordered penalty cells, exact selected event roots,
complete reconstruction recipes, labels, multiplicities and feature-swap
rescaling. Fresh validation rechecks the three event roots, matches the
three independent point certificates, and rejects corrupted counts, gaps
and ordering. This inherits the existing global interval proofs and does
not close unrestricted full-ray selector validation or the uniform
event-input interface outside this established ray.

**2026-12-06 update.** Both unrestricted anchor-point benchmarks were stopped
at the user's request, with logs and explicit stop records preserved. They
did not resolve their first feasibility query. The pre-exchange low-ray
point `(3/10,99999/100000,1/2000)` now has a fresh global certificate:
48.4 seconds, 282 exclusion leaves and two common/common configurations
(`mais-exact-low-preexchange-v3`). The earlier generic proposal set failed
to certify this point; its unresolved cover is retained, not treated as an
exclusion or a mathematical counterexample.

The new `inverse-event-transport.md` proves exact transport of the existing
activation and exchange roots into the inverse systems, including seam
identification and distinct-orbit equality. Its global multiplicities inherit
the hash-checked existing global certificates. It does not close the
unrestricted end-to-end event-selection audit. Additional exceptional CAD
controls passed in `projection-exception-controls-v1.json`.

Completed fresh unrestricted-point certificates (all six oriented charts):

* `(3/5,9/10,1/100)`: one common/common orbit, two configurations;
* `(3/10,99999/100000,1/1000)`: one common/common orbit, two configurations;
* `(3/10,99999/100000,1/250)`: one common/affine orbit, two configurations;
* `(3/5,10/9,1/90)`: the physical feature-swapped anchor point, two configurations.

The reports and independent process logs are under
`experiments/output/generic-certified-anchor-point-v2`,
`mais-exact-low-common-v1`, `mais-exact-low-affine-v1`, and
`mais-exact-dual-anchor-v2`. The inverse-map identity certificate and fiber
controls are separate evidence. The unrestricted strict-descent anchor
searches have not yet completed and do not certify an answer merely by
running. All earlier full-ray certificates remain preserved.

### Unified input validation update (2026-12-06)

`solver/mais_classify.py` now integrates exact point inputs, isolated polynomial
root inputs (including singular isolated parameter tuples), and fresh global
tie/interface certification. The unequal exchange and activation examples
both complete through this entry point with all physical reconstruction
data. Independent objective correspondence checks reject eight corrupted
event outputs. See [the scoped validation record](unified-exact-input-validation.md)
for input conventions, demonstrated exceptional cases and remaining limits.
This does not establish general singular-event execution or arbitrary-ray
transition extraction.

Remaining before declaring the revised objective complete:

1. **Closed by `end-to-end-completeness-audit.md`:** reduction dependencies,
   projection/lifting correspondence, complete reconstruction and labels,
   multiplicities, boundary fibers, transition semantics and disappearance.
   This is an analytic/source audit with exact checks, not formal verification
   or a claim of an unrestricted non-axis ray execution.
2. Extend the demonstrated isolated tie/interface path to general event
   extraction and ordered ray output, and validate exceptional stationary
   fibers. Singular parameter-root tests are not singular stationary-event
   tests. Point samples on either side are not an exact tie certificate.
   The general event predicates, full fiber output, exact event-order merger
   and finite-phase closure implementation now exist. Focused singular,
   continuum, activation, closure and count controls pass; these synthetic
   controls do not constitute a full-model unrestricted ray replay.
3. Independently reconcile the new selector with the established complete
   rays, equal-importance results, sparse region and coexistence evidence.
   The unrestricted anchor projection benchmark remains deferred to the
   Milestone 7 audit as directed; it is not a prerequisite for every proof.
4. Update the master theorem, theorem register and reproducibility export
   only to the scope actually established. Do not turn a formula emission,
   an unfinished computation or this proof construction into a claim of
   completed model-wide validation.
