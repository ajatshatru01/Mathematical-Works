# MAIS-O51: exact algorithmic classification theorem

Date: 2026-12-07. Status: **verified analytic theorem under the stated
dependencies, with exact computational correspondence checks**. Milestone 6
is complete under the revised exact-algorithmic criterion. Independent final
release auditing remains in Milestones 7–8. This is not a Lean formalization,
a novelty claim, or a practical runtime guarantee.

## Domain, objective and exact input

Let X,Y be independent with law S delta_0+(1-S)Uniform[0,1], where
0<S<1. Let I>0 and lambda>0. Set q=1-S, mu=q/2 and
v=q/3-q^2/4. Minimize over all real weights and biases

    J = E[(X-(w1^2 X+w1 w2 Y+b1)_+)^2]
        + I E[(Y-(w1 w2 X+w2^2 Y+b2)_+)^2]
        + 2 lambda w1^2 w2^2.

An executable exact parameter is a rational or a real algebraic number
specified by an integer polynomial and an ordered distinct-real-root index.
For arbitrary real parameters the theorem gives a semialgebraic
characterization, without claiming finite machine encodings for them.
The zero-penalty boundary below is a closure of positive-penalty phases;
classification of the objective at lambda=0 is not asserted.

## Theorem

For every admissible triple the following model-specific rule selects exactly
one minimum value and every global minimizer. For algebraic input the rule
has a finite exact implementation. For fixed algebraic S,I it gives a finite
ordered refinement of the entire positive penalty ray, including the exact
winning fibers, labels, multiplicities, event sets and disappearance threshold.
Its parameter formulas characterize the normalized domain and its boundary
joins without requiring an enumerated table of three-dimensional cells.

**1. Explicit candidate relation.** Write T_k(u)=(max(u,0))^k and

    M(alpha,z,b) = S^2 T_2(b)
      + Sq/(3 alpha) [T_3(b+alpha)-T_3(b)]
      + Sq/(3 z) [T_3(b+z)-T_3(b)]
      + q^2/(12 alpha z)
        [T_4(b+alpha+z)-T_4(b+alpha)-T_4(b+z)+T_4(b)].
    F_S(alpha,z,b) = q/3 + M(alpha,z,b) - partial_alpha M(alpha,z,b).

The derivative is taken before any coordinate substitution. This formula is
used only at nonzero alpha,z; axes are handled separately. For each
sigma in {-1,1}, let a,t>0 and

    H = F_S(a,sigma*t,b1) + I F_S(t^2/a,sigma*t,b2)
        + 2 lambda t^2,
    D = 12 a^3 t^5,       N = D H.

Use the corner order (b,alpha+b,z+b,alpha+z+b). For sigma=1 the six
closed codes are ----, ---+, --++, -+-+, -+++, ++++; for sigma=-1 they
are ----, -+--, -+-+, ++--, ++-+, ++++. Replace each truncated power by
its chamber polynomial, with the corresponding closed corner inequalities.
Each of the 36 code pairs for each sign supplies the polynomial conditions

    a N_a - 3 N = 0,       t N_t - 5 N = 0,
    N_b1 = N_b2 = 0,       N - u D = 0.

Together with a,t>0 and the corner inequalities, their union is C_p(x,u),
where p=(S,I,lambda), x=(sigma,a,t,b1,b2). Multiplication of second-output
corner inequalities by a is valid because a>0. No zero denominator is allowed.
The relation is a union of physical points, not a multiset of chart roots.

**2. Global value selection.** Put A=min(1,I)v. Select u by

    u <= A,
    (u=A or exists x C_p(x,u)),
    not exists y,h (C_p(y,h) and h<u).

Exactly one u satisfies these conditions, and it equals min J. All feasible
critical values are finite in number, although their fibers need not be finite.
One may select them directly without enumerating every stationary point.

**3. Complete physical recovery.** For every x with C_p(x,u) at the selected
value, return

    (sqrt(a), sigma*t/sqrt(a), b1,b2)

and its simultaneous weight reversal. If u=A also return (±1,0,0,mu)
when I<=1 and (0,±1,mu,0) when I>=1. Both pairs occur when I=1.
These are all minimizers. In particular, the dropped-coordinate bias on an
optimal axis is unique, so no inactive-bias continuum must be added.
The independently established sign and bias theorems further imply sigma=-1
and b1,b2>0 for every non-axis winner.

**4. Labels and multiplicities.** Evaluate the two physical corner-sign
vectors and a^2-t^2 on the entire selected fiber. A zero corner receives
the canonical '+' label; equal magnitudes are explicitly labeled. The sign
of a^2-t^2 identifies the larger weight magnitude. A zero-dimensional fiber
is counted by distinct physical roots, with two configurations per sign orbit.
An included positive-dimensional semialgebraic fiber has continuum cardinality
and is returned as a set of exact cells, not as finitely many samples.
This handles repeated roots, merged branches and chamber overlaps without
assuming nonsingular Hessians. It does not assert that a continuum actually
occurs at some parameter of this model.

**5. Phases, events and ordering.** Apply exact projection and lifting to
the global winning graph, retaining the value and all physical coordinates.
Include all physical corner polynomials and a^2-t^2 as label cuts. A cell is
specified by its projection tower, algebraic root indices and section/sector
choices over its parent; its sample alone is not its output definition.
For a fixed algebraic S,I, sort the penalty endpoints by exact real algebraic
order and retain every interval and every boundary fiber.

A tie requires distinct physical winners at the selected value. A coexistence
event requires u=A and a non-axis winner. An interface requires a zero physical
corner. A chamber change additionally requires opposite one-sided corner
labels at a common limiting winner. An exchange requires distinct left-only
and right-only limiting winners. The one-sided relation is the exact condition

    for every eps>0 there exist lambda',u',y with
    0 < side*(lambda'-lambda) < eps, ||y-x||^2 < eps^2,
    lambda'>0 and y a global winner at lambda'.

Persistent event intervals are retained. All boundary records also include
left/at/right labels, dimension and multiplicity. Consequently a degenerate
fiber change is not discarded merely because named exchange and activation
flags are false. The finite output is a refinement, not necessarily the
smallest phase partition; an algebraic cut alone is not called a transition.

For a specified finite labeled pattern, existentially select its distinct
winning roots and universally require every winner to be among them, together
with the axis flag. Positive-dimensional patterns use the whole fiber relation.
These are exact phase-membership predicates. Their closures through admissible
parameter triples define incidence and joins to I=1, participation and
lambda=0; this does not extend stationary coverage to lambda=0.

**6. Disappearance and participation.** Let B(S,I) be the set of positive
penalties for which the selected value is strictly below A, and set

    lambda_c(S,I) = sup B(S,I), with sup(empty)=0.

The established finite threshold bound makes this supremum finite. Below a
positive threshold every winner is non-axis; at it the axes win and the full
fiber rule decides all non-axis co-winners; above it precisely the optimal
axes win. When lambda_c=0, axes alone win at every positive penalty.
Equivalently the exact threshold relation requires c>=0, no subaxis penalty
larger than c, and, if c>0, subaxis penalties arbitrarily close to c from
below. This is implemented in `critical_minimizer_graph.py`.
The participation region is exactly lambda_c>0. Its boundary and the
established cutoff I_*(S) are identified by the same parameter predicates;
no conjectured numerical cutoff is substituted for root selection.

**7. Feature-swap duality.** Solve directly at I>1 or normalize to
(S,1/I,lambda/I), swap physical features back and multiply the minimum value
by I. In particular lambda_c(S,I)=I lambda_c(S,1/I). Restore the original
feature labels. Simultaneous sign reversal and feature swapping are different
operations: an asymmetric equal-importance swap family has four configurations,
a symmetric family two, and the axes four.

## Proof and implementation correspondence

The existence and optimizer-bound theorems in
`directive-foundations-2026-11-28.md`, with the axis theorem, ensure a global
minimum is attained. Global coercivity in unrestricted bias directions is
neither needed nor claimed. The independent truncated-power identities and
first-jet matching make H continuously differentiable at every non-axis
interface. Thus every non-axis minimizer belongs to C. Every point of C is
an actual feasible configuration with its stated value. An incorrectly
selected value above min J would therefore either exceed A or have a smaller
feasible global stationary value, contradicting rule 2. This proves both
soundness and completeness, including all ties.

Each smooth chamber critical locus has a finite semialgebraic decomposition
into path-connected differentiable pieces. The derivative of H along each
piece vanishes, hence its value is constant. This proves finite critical
values without assuming finite stationary fibers. Strict value descent
therefore terminates. The inverse stationary backend is an equivalent reduced
candidate system by `algorithmic-coverage-audit.md`; its extra stationary
points cannot defeat a genuine lower global optimum, and all global roots
are covered. Failed numerical proposals are not exclusion certificates.

Full coefficient/reductum projection with principal subresultants and exact
real-root lifting handles degree drops and nullified fibers. The source
correspondence and quantifier semantics are audited in
`end-to-end-completeness-audit.md`. This is an explicit algorithm on the 72
model systems and their event polynomials, not an appeal to unspecified
quantifier elimination. Algebraic coefficient prefixes, complete cell towers
and exact ordering give finite output under ideal exact arithmetic and the
stated library-operation assumptions. No useful resource bound is asserted.

Cell disjointness and the physical reconstruction bijection prove the counting
rule. Semialgebraic closures prove the stated event and join predicates.
The minimum value is a finite concave function of positive lambda and hence
continuous there. Once axes win, increasing lambda makes every non-axis
configuration strictly worse because its penalty slope is 2t^2>0. These facts
prove the threshold assertions, including continuous disappearance with no
non-axis co-winner. The objective identity under feature swapping proves rule 7.

## How to obtain an answer

Current audited entries, run from the research directory with the repository's
Python environment and fresh output paths:

    python solver/mais_classify_v3.py point S I L --backend inverse --report point.json --checkpoint point-checkpoint.json
    python solver/complete_exact_ray_v4.py S I --report ray.json

Replace S,I,L by exact inputs. Use the documented integer-polynomial root-index
syntax in `disappearance_selector.real_input` for algebraic inputs. The point
entry also accepts certified joint-root inputs. Its `auto` backend may use
proved certificate shortcuts before falling back to inverse selection.
The conservative specification and root-cell solver are
`critical_minimizer_graph.py`; event and closure queries are in
`exact_classification_query.py`. Formula emission alone is never a solved run.
Long runs must use `run_instrumented.py` and fresh durable log directories.

## Evidence, completion and remaining audit

The original-objective audit checked all 12 scalar extensions, eight interface
first jets and all 72 systems symbolically. Focused controls covered false
claims, exceptional fibers, event ordering, recovery and fallback. An actual
assembled axis ray passed. Independent reconciliation matched all five fixed
global cases and reconciled equal-importance families, anchor/dual, low-ray
events and sparse evidence; see `established-case-reconciliation.md` for the
distinction between fresh root checks and inherited global exclusions.

These proofs and demonstrated nontrivial cases satisfy the revised Milestone 6
criterion. This completion does not relabel every historical certificate as
freshly replayed, claim unrestricted non-axis ray execution, or assert that
all possible exceptional types occur. Milestones 7–8 retain the deferred
unrestricted anchor comparison, final independent dependency/export replay,
adversarial checker review and publication assembly. Prior-art/novelty review
is separate. No external independent audit or full Lean verification is claimed.
