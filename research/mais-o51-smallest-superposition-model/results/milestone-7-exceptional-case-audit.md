# Milestone 7: exceptional-case audit

**2026-12-23.** The [final chamber proof](intermediate-singularity-bands.md)
supersedes the partial strict-interior bounds below for both chambers.
The singular mixed/common seam example remains valid. See the
[research-export audit](milestone-7-export-audit.md) for fresh checks
and the limits of the independent verification. Earlier entries are historical.

**Superseding band audit, 2026-12-22.** See strict-interior-band-audit.md.
The verified strict mixed-weak exclusion reaches 3/4 and common/common
reaches 9/32. Both include the upper endpoint. These results concern
singular global winners only. The higher-S interiors remain unresolved
outside the existing exclusions. The earlier status entries follow.

**Update 2026-12-22.** The four positive-penalty examples in
stationary-branch-mergers.md establish actual triple and double stationary
roots, local branch mergers and common local ties. Each loses to an axis.
The current strict-interior singular global winner exclusions cover
mixed through S=13/25 and common through S=1/32, plus the shape exclusions
in ordinary-interior-comparison.md. See common-low-fourth-order.md for
the new strip. The remaining global occurrence question and the unrestricted
selector comparison are still open.

**Update 2026-12-21.** The previous open physical singularity occurrence
question is settled affirmatively by `singular-interface-winner.md`.
Its mixed/common seam winner has Hessian nullity one and precisely two
sign-related configurations. Universal finiteness is now established
in `finite-minimizing-fibers.md`.
The following 2026-12-07 audit is retained for its original scope.

Date: 2026-12-07. Status: **verified focused audit; occurrence limits explicit**.
This record audits existing claims and the current exact backend. It does not
claim a new exhaustive enumeration of exceptional loci or a new global-cover
replay. It leaves Milestone 7 as a whole open.

## Findings by phenomenon

| Phenomenon | Established model evidence | Fresh audit and remaining scope |
| --- | --- | --- |
| Activation interface | The unequal low ray has a global common/affine interface, one sign orbit, two configurations | Replayed the exact inverse root, seam identity, feasibility and strict subaxis comparison; global exclusion inherited from the established certificate and separately verified unified event |
| Intersection of transition loci | At equal importance SB, symmetric and asymmetric axis-tie curves meet; the internal exchange curve terminates there | Replayed strict interference/slope separation; the accepted global triple-point proof supplies exhaustion and analytic continuation. This is not enumeration of all intersections in three parameters |
| Exchange meeting disappearance | At SB there are two symmetric configurations, four asymmetric configurations and four axes: ten total | Verified counting convention and boundary-tail control; distinguished parameter-curve incidence from the fixed-ray exchange flag |
| Repeated algebraic roots | Existing exact input/geometry controls support them | Current V2 backend replayed (x^2-p)^2=0, counting distinct roots rather than polynomial multiplicity. This is synthetic, not proof of a repeated global stationary root in MAIS |
| Merged branches | Exact graph representation retains coincident branches and their boundary fibers | Replayed root merger and intersecting-root-locus controls; multiplicity changes are reported even when named event flags are absent. Synthetic tests do not establish non-axis branch merger in MAIS |
| Degree drop or nullification | Required by the general exact procedure | Replayed p*x^2+x-1=0 and p*x=0 with exact parent root indices, retaining the exceptional fibers |
| Positive-dimensional minimizing fiber | The general procedure retains such fibers if they occur | Current backend retained the continuum at p=0 in p*x=0; dimension-change controls passed. Neither existence nor universal absence of a non-axis continuum in MAIS is proved by these tests |
| Axis endpoint | Positive-penalty optimal axes have unique biases and finite configurations | Analytic axis theorem excludes an axis-bias continuum. Continuous disappearance means non-axis minimizers approach the axes, not that a continuum minimizes at the threshold |

## Independent steps and proof dependencies

The fresh run is `experiments/audit_exceptional_cases.py`; its result is
`certificates/exceptional-case-audit-v1.json`. Each synthetic test uses the
current `exact_graph_cells_v2.py`, then independently reconstructs its root
paths from the serialized projection tower. Fiber counts are compared with
the elementary exact solutions of the test equation at every parameter cell.
The two-parameter test (x-p)(x-y)=0 gives one root on p=y and two off it.
It verifies intersecting algebraic loci, not globally competing model phases.

Deleting the projection tower must fail. Retaining a non-axis winner above
disappearance must fail. The boundary contract detects a 2/1/2 orbit merger
without requiring named event flags, and detects changing dimension even if
all three neighboring fibers have continuum cardinality. The ten-configuration
boundary control checks output semantics only; its model truth comes from
the separately established SB proof.

The activation replay checks a root of the inverse equations by exact
contraction and verifies the common/affine seam identity. At the seam the two
chart descriptions represent the same physical orbit. Its canonical affine
owner avoids double counting. The earlier unified activation report includes
fresh global competitor exclusions; this audit checks the pinned validation
hash, and does not recompute that full cover.

For the SB triple point, the independent Bernstein slope checker proves

    579/1000 < t_symmetric < 582/1000,
    571/1000 < t_asymmetric < 573/1000.

Hence 2*t_symmetric^2 > 2*t_asymmetric^2 > 0. These are the penalty
derivatives of the two optimized losses, so the loss crossing is transverse.
The strict contraction/Hessian and global exhaustion arguments in
`milestone-4-sparse-exchange.md` supply the branches, their global tie and
local continuation. Their full global covers were not replayed in this run.
`milestone-4-complete.md` supplies the surrounding complete equal-importance
classification. The Sx boundary in `milestone-4-global-crossing.md` separately
illustrates a change between continuous and jump disappearance; it must not
be confused with an isolated nonsingular two-non-axis exchange.

## Endpoint semantics: important distinction

`PhysicalEvents.event('exchange')` requires distinct non-axis winners with
opposite one-sided survival along a fixed positive-penalty ray. At SB and
lambda=lambda_c, no non-axis winner survives on the right: axes alone win.
Thus the fixed-ray exchange predicate is false there. The correct records
are a non-axis tie, axis coexistence, and membership in the parameter closure
of the internal-exchange locus from nearby sparsities. A false exchange flag
must not erase this endpoint. The assembled theorem retains the complete
boundary fiber, neighboring signatures and parameter-closure predicates.

This is a clarification of scope, not a discovered counterexample to the
winner-selection theorem. Likewise a repeated eliminant root is not by
itself a repeated physical minimizer, and a singular stationary Jacobian
does not by itself imply a positive-dimensional minimizing set.

## What this audit does and does not close

Verified: the stated exceptional output semantics, focused current-backend
controls, real interface identification, known triple-point transversality,
and separation of actual model evidence from synthetic examples. No missing
winner was found by these checks. The axis-fiber finiteness argument is analytic.

Unverified as occurrence claims: existence or universal absence of arbitrary
non-axis continua, all possible singular global stationary roots, and a full
geometric list of intersections throughout the three-parameter domain.
The exact classification theorem provides decision/description procedures
for these fibers; it is not itself an executed occurrence census.

Consequently this item is complete as an audit of established examples and
algorithm-support claims. If Milestone 7 requires an explicit universal
occurrence/absence classification, that stronger sub-obligation remains open
and must not be marked closed by these synthetic tests. The deferred general
selector comparison and final independent export replay also remain separate.

## Reproduction

Run the checker with `solver/run_instrumented.py`, a fresh log directory and
the repository Python environment. The checker requires a fresh certificate
destination and assertions enabled. Current logs are in
`experiments/output/exceptional-case-audit-v1/`: named stages, actual interpreter
resource samples, stdout, stderr and completion status are retained. Replaying
a successful frozen checker requires choosing a new report path or importing
its `verify()` function and writing a new report, not overwriting evidence.
