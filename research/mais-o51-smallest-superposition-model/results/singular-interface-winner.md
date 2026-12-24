# An isolated singular global minimum at the mixed/common interface

**Verified counterexample, 2026-12-21.** Universal nonsingularity is false.
There is a positive-penalty, unequal-importance, unequal-magnitude global
minimum with physical Hessian nullity one. Its entire minimizing fiber
consists of two sign-related configurations. The strict interiors of both
neighboring chambers are locally free of singular minima near this example.

## Exact input and winners

Set S=4/5. Use the unique real zero in the closed rational box in
`certificates/singular-interface-winner-v1.json` (root.center and root.radius,
in order d,f,I,lambda,V). The following decimals are for identification only.

    d       0.8929961957077716
    f       0.08524759611579112
    I       0.9996344690898986
    lambda  0.03678326845761015
    V       0.05618495852310637
    rho     0.6366764879720218

Let the weight pair be ±sqrt(rho)(1,-d), with biases rho d f and
rho d(1-d). Feature 1 has larger magnitude. The first chamber is ++-+
and the second has corner signs ++-0, represented by mixed ++-- at g=1
and common ++-+ at g=0. These describe the same physical orbit.

Use the ordered shape charts of the exact classification theorem.
For the weak feature the normalized bias is d(1-d)g in mixed and
d(1-d+dg) in common. In each chart expand the original objective as

    J = K - 2 rho B + rho² T,     P = (K-V)T - B².

Here T>0 on actual non-axis shapes by the positive penalty. Thus
J-V=T(rho-B/T)²+P/T. For an affine weak feature, even relaxing its
activation constraint and centering its affine bias gives a lower bound.
The five root equations in the first orientation common chart are

    P = P_d = P_f = P_g = det Hess_(d,f,g) P = 0 at g=0.

Differentiate before restricting g. Rational contraction with the inverse
center Jacobian proves existence and uniqueness in the reported box.
The contraction test rejects a displaced loss. The root has B,T>0,
rho=B/T and V<I var(X)<var(X), so both axes lose strictly.
Independent reconstruction uses the scalar loss at physical signals rho
and rho d² with interference -rho d. Under the change
g_common=(1-d)(g_mixed-1)/d, the comparison polynomials agree through
second order at the interface. This coordinate change is regular for
0<d<1. Since the scale direction is positive and the transverse (d,f)
block is positive definite, the determinant equation gives precisely one
physical zero mode by the Schur complement and stationarity. This is
independent of root multiplicities in any elimination calculation.

## Strict local isolation on both sides

Write x=(d,f), z=g in common and z=1-g in mixed. For each side let
x(z)=x0+az+bz². Choose a and b successively to annul the coefficients
of z and z² in P_x(x(z),z). Each solve has the same invertible transverse
Hessian. Stationarity gives zero constant gradient. The determinant
equation makes the linear path tangent to the kernel, so the constant,
linear and quadratic coefficients of P along this path vanish exactly.
These identities follow algebraically, independent of interval widths.

Take |x-x0|_infinity <=1/64, with 0<=z<=1/32 in mixed or <=1/128 in
common. Each path stays inside the corresponding rectangle. Bernstein
bounds give P_xx >= m Id with m=1/50 throughout each rectangle.
Taylor coefficient bounds give P(x(z),z)>=c z³ and
|P_x(x(z),z)|<=C z³ using the Euclidean norm. Strong convexity in x,
followed by completing the square, gives the lower bound

    P(x,z) >= z³ [c - C² z_max³/(2m)].

The independent 256-bit Arb replay bounds the bracket above zero by
1.46e-6 in mixed and 1.12e-4 in common. At z=0 strict transverse
convexity gives equality only at x0. The positive inward cubic terms
are compatible with C² regularity across the seam. A two-sided smooth
third-derivative test at the seam would incorrectly discard this winner.

## Global comparison

The gap cover uses the full closed unit shape cubes in both orientations,
with weak affine, mixed and common chambers. The structural sign, bias
and chamber theorems reduce every non-axis global candidate to these
charts. The replay rebuilds the quadratic from the original scalar loss.
For gap leaves it uses the lower box endpoints for I and lambda and the
upper endpoint for V. This lowers J-V pointwise because the second
scalar loss and the penalty multiplier are nonnegative. Positive
Bernstein coefficients for this modified P prove strict exclusion.
The test only needs T>0 at physical points. For tube leaves it checks
containment in the rectangles above, including uncertainty in x0.

| Larger feature | Mixed | Common | Affine |
| --- | ---: | ---: | ---: |
| 1 | 1286 | 1163 | 1 |
| 2 | 186 | 192 | 1 |

All 2829 leaves replayed, including 7 tube leaves, with no remainder.
The original cover uses integer de Casteljau subdivision. The checker
uses explicit integer binomial subdivision matrices and traverses both
children of every internal node. The scope is one exact input and its
feature-swapped dual. The dual has importance 1/I, penalty lambda/I,
minimum V/I and swapped weights and biases.

## A local curve of singular global winners

The example persists for all S in some open interval about 4/5, with
I, lambda and the winning shape varying analytically. In fact the
contraction uses an invertible center preconditioner and bounds the
derivative of the preconditioned fixed-point map strictly below one on
the root box. Hence the five-equation Jacobian in (d,f,I,lambda,V)
is invertible at the root. The implicit function theorem applies with
S free. All strict feasibility and axis inequalities persist, as do
positive transverse curvature and the two strictly positive inward
cubic coefficients. The same Taylor argument on smaller rectangles
therefore gives uniform strict local isolation along this curve.

If a sequence of nearby curve points had other global winners or the
continued orbit failed to win, choose a different global orbit at each
such point. The bounds in B1 of `directive-foundations-2026-11-28.md`
are uniform locally, so a subsequence converges to a global winner at
the example. Fixing the overall sign puts the limit at the certified
shape. The only adjacent charts there are the two used in the local
proof. Uniform local isolation contradicts a different orbit with value
at most the continued value. This proves the assertion without a
numerical interval length. Local uniqueness of the implicit branch
also puts every nearby singular global seam winner on this curve.

## Consequences for the strict interiors

For the strict chambers, use the polynomial P with the candidate's own
value V. At any singular interior minimum with invertible transverse
block H, the kernel is spanned by n=(-H^{-1}P_xg,1).
The smooth function P cannot have a nonzero third derivative along n
at a minimum. The checker `experiments/singular_interior_guard.py` bounds
the second and third derivatives over seven-dimensional rational boxes
by Bernstein coefficients and evaluates the contraction with Arb. The
signed cubic is strictly negative in mixed and strictly positive in common.
The box centers are the rational root proposal with g=1 or 0 respectively
and S=4/5. The radii in (d,f,g,I,lambda,V,S) are 10^-6 in mixed and
10^-7 in common. See `certificates/singular-interior-guard-v2.json`.

Consequently some open **parameter** neighborhood of the example has
no singular global winners in either strict interior. Indeed a contrary
sequence has a converging subsequence of winners by the uniform local
compactness bounds (S,I,lambda stay away from their endpoints).
Continuity and comparison against each fixed competitor make its limit
a winner at the example. The complete fiber above forces the same
orientation and seam, and convergence of the chart coordinates and values
puts the subsequence inside one of the two guards. This proves existence
of a parameter neighborhood without equating its radius to a shape-box
radius. Regular seam roots may also occur nearby.

For each fixed 0<S<1 the possible strict-interior singular parameters
form a semialgebraic subset of dimension at most one in (I,lambda).
Indeed the bias equation E=0 is a smooth surface by E_g>0 on the
feasible open locus in `nonaffine-bias-regularity.md`. Physical
singularity there is equivalent to rank loss of the rational map to
importance and penalty. Sard's theorem gives measure zero for its
critical values. Semialgebraicity follows by projection and implies
dimension at most one. Both feature orientations are smooth parameter
changes and a finite union preserves the bound. Thus for each S, except
possibly finitely many I, only finitely many positive penalties can have
strict-interior singular winners. This does not exclude all such penalties.

**Open.** Occurrence or absence in the two full strict interiors and
classification of other interface singularities remain separate questions.
Universal finiteness is now proved in `finite-minimizing-fibers.md`.
This witness settles occurrence of physical singular global winners.

## Reproduction

Use the recorded Python, SymPy and python-flint versions with assertions
enabled. From the experiments directory, run the following in a fresh
copy with the named output destinations absent, preserving original data.

    python singular_witness.py
    python singular_tube.py
    python singular_gap_cover.py
    python audit_singular_winner.py
    python singular_interior_guard.py

The numerical search in the first script uses SciPy and contributes no
proof. To replay frozen inputs without rewriting reports, call
`audit_singular_winner.run()` and `singular_interior_guard.guard(code)`
for the two codes. The audit shares the rational contraction routine,
the Bernstein basis converter and the scalar moment library. It rebuilds
the objective, local bounds and cover checks independently of the search.
