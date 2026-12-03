# Independent exact cover of the target search rectangle

Date: 2026-11-29. Status: EXACT_COMPUTATIONAL_CERTIFICATE for coverage and the stated exclusions. Global optimality remains UNRESOLVED.

Fix S=1/2,I=1,lambda=1/100. Put t=|w1*w2| and, by feature-swap symmetry, a=max(w1^2,w2^2), c=t^2/a. The axis is beaten by the rational-coordinate witness in target-search-window.md. Its objective is less than U=91/1000. T40 excludes t outside (13/200,107/50). T23 gives a <= (4+sqrt(10))/(4-sqrt(10)) < 9, because sqrt(10)<16/5. Thus every global minimizer has a representative in the closed rectangle

    [13/200,107/50] x [13/200,9], with a>=t.

For alpha>0 the scalar lower bound is

    f(alpha)=5(1-alpha)^2/48 for alpha<=1,
             (alpha-1)^2/[6(alpha+1)^2] for alpha>=1.

For a closed box [t0,t1] x [a0,a1], c lies in [t0^2/a1,t1^2/a0]. Therefore, for BOTH signs and ALL biases,

    J >= min_[a0,a1] f + min_[t0^2/a1,t1^2/a0] f + t0^2/50.

The two interval minima are exact: f decreases up to 1, increases after 1, and is zero at 1. Exclude a box only if this bound is strictly greater than U. A box with a1<t0 lies strictly outside the chosen orientation. All other leaves are explicitly pending. In particular no rounding, gradient test or presumed local uniqueness is used.

The binary tree in certificates/target-scalar-cover.json records each cut and both children. The separate checker reconstructs the closed boxes from the fixed root, checks every cut is interior and checks every exclusion with Fraction arithmetic. The children share their boundary, so there are no unverified interface gaps. An additional exact area check detects inconsistent accounting, although recursive coverage, not area alone, is the completeness proof.

Reproduction:

    python experiments/build_target_cover.py
    python experiments/check_target_cover.py

Use paths relative to this problem folder, or prepend the problem path from the repository root. The generator and checker do not import each other.

Results: 184 leaves excluded by loss, 109 by orientation, 1933 pending. The hull of all pending leaves proves the additional necessary bounds

    6229/25600 <= t <= 11621/6400,
    281/1024 <= max(w1^2,w2^2) <= 38359/12800.

These are outer bounds, not assertions that each point in the hull is competitive. The full tree retains the more informative union of pending boxes. The checker explicitly returns global_optimality_verified=false and status=UNRESOLVED. Adversarial tests delete a child, invent a root exclusion and shrink the root rectangle; all are rejected.

Remaining obligation: strengthen the lower bound by preserving the coupling through a shared bias in each output, then certify the neighborhood of any surviving minimizer. Repeating subdivision with this same scalar bound alone will not generally resolve that obligation.
