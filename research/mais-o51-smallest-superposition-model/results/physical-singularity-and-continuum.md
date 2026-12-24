# Physical singularity and continuous minimizing fibers

**Update 2026-12-21.** See `singular-interface-winner.md` for a certified
singular global winner and `finite-minimizing-fibers.md` for universal
finiteness. These answer both questions left open in the original
reduction below. Strict-interior singular occurrence is separate.

Date: 2026-12-07. **Verified reduction; universal occurrence/absence unresolved.**
This separates the stronger Milestone 7 request from the algorithmic coverage
theorem. A finite exact decision procedure is not an executed answer to the
existential question over all parameters.

## Definitions

Fix 0<S<1, I>0, lambda>0. On a non-axis sign orbit use physical coordinates
x=(a,t,b1,b2), a=w1^2>0, t=|w1*w2|>0. A **singular non-axis winner** in
this record means a global minimizer at which the physical 4-by-4 Hessian
of J in x is singular. It does not mean a repeated eliminant root, a singular
auxiliary parameterization or an arbitrary polynomial system with redundant
equations. The weight-to-x map is a local diffeomorphism on a fixed non-axis
sign branch, so at a stationary point Hessian singularity is coordinate
invariant under this change.

A continuous minimizing family means a positive-dimensional semialgebraic
fiber of physical global minimizers at one fixed parameter triple. It is
not a moving minimizer as lambda varies, a finite coexistence set or an
axis limit at disappearance.

## Lemma 1: the objective is C2 near every non-axis winner

The sign and bias theorems give opposite weight signs and strictly positive
biases. For each scalar output alpha>0 and b>0, the first two corners b
and b+alpha are strictly positive. The only available activation interfaces
are b-t=0 and b+alpha-t=0. In the independent truncated-power formula,
adjoining chamber expressions agree through all second derivatives at these
two interfaces. The symbolic check verifies all nine second partials in
(alpha,t,b) at each interface, before any physical substitution. Smooth
composition with alpha=t^2/a preserves this statement for the second output.

This argument deliberately does not claim C2 at b=0. The atom at (X,Y)=(0,0)
has a squared positive-part contribution there, and the false all-interface
C2 claim is rejected by the checker. Strict positive bias is essential.

## Lemma 2: every nonisolated non-axis winner is singular

Let x_n be distinct global winners at the same parameters with x_n -> x,
where x is a non-axis winner. The points eventually lie in the C2 neighborhood
from Lemma 1. All their gradients and the gradient at x vanish. Select a
convergent subsequence of the unit secants v_n=(x_n-x)/||x_n-x|| with unit
limit v. Differentiability of the gradient gives

    0 = [grad J(x_n)-grad J(x)]/||x_n-x|| = Hess J(x) v_n + o(1).

Consequently Hess J(x) v=0 with ||v||=1. A positive-dimensional minimizing
fiber has a nonisolated point in its non-axis portion; the axes are a finite
set with unique optimal biases. Therefore a continuous minimizing family
implies a singular non-axis global winner.

The converse is false without additional model-specific arguments. The
polynomial x^4+y^2 has a unique strict minimum at the origin with singular
Hessian. The checker verifies this elementary counterexample. Thus proving
finite multiplicity alone does not exclude singular winners.

## Lemma 3: an exact polynomial test without a determinant expansion

In any physical chamber let J=N/D and D=12*a^3*t^5>0, as in the assembled
theorem. Set R_i=D*N_i-N*D_i and

    P_ij = D*N_ij - N*D_ij.

The identity

    D^3 J_ij = D P_ij - R_i D_j - R_j D_i

holds off stationarity as well. At a stationary point R_i=0, hence
Hess J=P/D^2. Singular physical winners are therefore exactly global
winning roots for which there exists a real vector h satisfying

    P h=0,       sum_i h_i^2=1.

The global-winning condition is indispensable. Solving the kernel equations
at stationary points alone includes saddles, folds and nonglobal minima.
The equality is checked symbolically for all 16 entries in each of the three
strong-common/weak-mixed, common or affine chart types; feature interchange
recovers the other orientation. Interface Hessians agree by Lemma 1, so
neither chart duplicates nor a chart boundary invalidate the physical test.

If E=(a N_a-3N,t N_t-5N,N_b1,N_b2), then at stationarity

    Jac E = diag(a,t,1,1) D Hess J.

The left factor is invertible. Thus for this particular four-equation
physical system, Jacobian singularity is equivalent to physical singularity.
This equivalence must not be assumed for arbitrary eliminated systems.

## Coverage already available

The complete equal-importance diagram gives finite counts for every S and
positive lambda, including the six-, eight- and ten-configuration ties.
It therefore excludes continuous minimizing families throughout I=1,
although finite counts alone do not establish Hessian nonsingularity.
The complete anchor and low unequal rays and the certified sparse region
also give finite fibers, including their event points and feature-swapped
duals. The general classification retains any additional positive-dimensional
fiber; that support does not settle its existence elsewhere.

## The remaining model-wide decision

To prove universal nonsingularity one must show emptiness, for all admissible
parameters, of the exact **global** winning relation intersected with the
normalized kernel equations in Lemma 3. Such an exclusion would also prove
universal absence of continuous minimizing families by Lemma 2. If the set
is nonempty, an exact global witness is required, followed by a separate
local-fiber dimension test; singularity alone cannot answer the continuum
question. No such global exclusion or exact singular winner is supplied here.

Existing local Hessian certificates and nonsingular branch continuations do
not cover the remaining normalized domain. The coverage audit explicitly
does not assert finite minimizing fibers there. Neither numerical searches
nor an unexecuted quantifier-elimination formula close this gap.

Evidence: `experiments/check_physical_singularity_reduction.py` and
`certificates/physical-singularity-reduction-v1.json`. The instrumented logs
are in `experiments/output/physical-singularity-reduction-v1/`. This record
must not be cited as a completed model-wide absence or occurrence theorem.
