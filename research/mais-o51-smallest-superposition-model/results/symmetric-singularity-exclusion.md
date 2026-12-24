# Equal-magnitude singular-global-winner exclusion

**Verified**, for 0<S<1, I>0 and lambda>0: every non-axis global
minimizer with equal weight magnitudes has nonsingular physical Hessian.
This does not assert the same for unequal magnitudes.

Opposite signs and positive biases follow from the global structural
theorems. Unique scalar optimal biases coincide at equal magnitudes.
The two fixed-interference signal stationarity equations, together with
their strictly negative signal derivatives, then force I=1. Write the
squared magnitude as r and the common bias as rH. The competitive symmetric
family theorem gives 0<H<1 and the common/common chamber.

Let A=E[(X-Y+H)_+^2], B=E[X(X-Y+H)_+]. Its stationary map is
r=2B_H/A_H, lambda=B/r-A. Strict bias curvature and the independently
replayed monotonicity lambda_H>0 for lambda>0 give
r_H=-r F_bb/A_H<0 and positive radial curvature
J_tt=-4r lambda_H/r_H. Here t is the magnitude of the interference.

After eliminating both biases, use a=t exp(eta), c=t exp(-eta).
Exchange symmetry splits the two-dimensional weight Hessian into the
positive radial mode and the antisymmetric curvature C=J_eta,eta.
At C=0, a negative fourth-order coefficient after eliminating the radial
mode rules out a local minimum, hence a global minimum.

For the scalar loss F(a,-t,b), let b'=-F_ab/F_bb and phi(a)=min_b F.
Then

    phi2=F_aa+F_ab b'
    phi3=F_aaa+3F_aab b'+3F_abb b'^2+F_bbb b'^3
    T=F_aab+2F_abb b'+F_bbb b'^2
    phi4=F_aaaa+4F_aaab b'+6F_aabb b'^2+4F_abbb b'^3+F_bbbb b'^4-3T^2/F_bb.

Evaluated at a=t=r, b=rH, these give

    C=2(r F_a+r^2 phi2)
    Q_fixed=2(r F_a+7r^2 phi2+6r^3 phi3+r^4 phi4)
    Q=Q_fixed-3(C_H/r_H)^2/J_tt.

The penalty depends only on t, so C_H/r_H is the required cross derivative
even though lambda varies along the stationary parameterization.
The implicit bias and radial eliminations are legitimate locally by their
positive second derivatives. All points considered here are interior to
the common/common chamber and the objective is analytic there.

The fourth-order formulas were checked by independent Taylor jets, and
the rational maps were independently rebuilt by a normalized moment series
using F=(1-S)/3+M-M_a and degree-two homogeneity of M. The checker rejects
an incorrect fourth-order coefficient. See
`certificates/symmetric-quartic-audit-v1.json`.

An independent exact rational Bernstein replay covers the entire open
(S,H) square. Each of 2,789 leaves proves C nonzero, lambda nonpositive,
loss above an axis, or Q negative. The 335 remaining boxes lie within
0<1-S,H<=1/128. Two max-coordinate cones exclude another 47 leaves.
The last two boxes satisfy 0<u<=1/524288 and
2047/4096<=v<=2049/4096, where u=1-S and v=H/u.
Exact identities N-Q_i C=u N_next remove vanishing factors on C=0.
The final numerator is strictly positive and the quartic denominator
strictly negative on the closed last rectangle. Since u>0, Q<0 there.

All dyadic partitions, coordinate identities, positive removed factors,
axis/penalty denominators and final signs were independently replayed.
Missing-leaf and reversed-sign controls were rejected. The assembled
certificate is `certificates/symmetric-singularity-exclusion-v1.json`;
reproduce with `experiments/replay_symmetric_singular_cover.py` in a fresh
research export (the script protects existing output).

This proof excludes zero curvature at **global** equal-magnitude winners.
It does not claim every sub-axis symmetric stationary point has positive
curvature: S=3/10,H=3/5 is an exact counterexample to that stronger claim.
The remaining model-wide obligations are unequal-magnitude common/common,
mixed-weak and their shared activation interface.
