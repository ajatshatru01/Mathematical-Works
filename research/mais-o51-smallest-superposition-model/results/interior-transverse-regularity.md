# Milestone 7 checkpoint — 2026-12-21

**Verified by integer replay.** At every unequal-magnitude global winner
in either strict non-affine interior, the Hessian restricted to fixed
weight ratio is positive definite. Consequently every singular winner
there has nullity one and its null vector changes the ratio. The
normalization n_d=1 loses no such winner. In addition, mixed-weak has
no global winner for 0<S<7/16. The existence of ordinary singular
interior winners is still open. No claim here excludes a singular seam.

## Proof and conventions

Use the ordered coordinates of `finite-minimizing-fibers.md` with d=1/a,
x=-log d, T=1/|w1 w2|, normalized biases b1=1-h and b2=1-dk in common
or (1-d)k in mixed. All four cube variables S,d,h,k are strictly between
zero and one. Work at fixed normalized biases when differentiating in x.
Let M be the normalized squared moment, B its signal derivative, D=M_b,
N=B_b, H=M_bb-T B_bb. The two importance weights are 1,w after rescaling.
For each feature D=TN and N>0 by the active signal integral. H>0 by
`nonaffine-bias-regularity.md`. Use the zero-level objective T²(J-V)
at the winning value V. Its Hessian at stationarity is the physical
Hessian up to positive scaling and invertible congruence.

After eliminating biases the TT entry is

    2C - N1²/H1 - w N2²/H2,    C=(1+w)q/3-V.

For S>=7/16, averaging the two axis inequalities gives
2C >= (1+w)(q/3+q²/4). The exact upper-strip replay proves
N[(q/3+q²/4)H-N²]>0 in each scalar chart, substituting T=D/N.
It includes S=7/16. Thus the TT entry is positive.

For smaller S, the replay partitions the ordered shape cube. It checks
the bias equation D1 N2-D2 N1=0, the strict signal signs, positive
penalty, axis comparisons and the feature-swap inequality. The latter
requires (1-w)(F2-F1)>=0. At a candidate let
P_i=sign_i(D_i B_ix-N_i M_ix), with signs +1,-1 respectively.
Both P_i are positive by the strict signal theorem and
w=(P1/N1)/(P2/N2). Equivalently use T=D2/N2 in both signal equations,
as in the polynomial tests in `audit_interior_radial.global_tests`.
The scale identity is B1+wB2=2CT. Thus 4L=T(B1+wB2)-2(M1+wM2).
The zero-level identity gives V=(1+w)q/3-(B1+wB2)/(2T).

On surviving boxes take y to be the relative increment of T. For each
feature form the matrix in x,y,b

    [ N M_xx-D B_xx     -D B_x       N M_xb-D B_xb ]
    [ -D B_x             D B         -D N          ]
    [ N M_xb-D B_xb     -D N          N H          ].

After taking its bias Schur complement and dividing by P_i, sum the
two matrices. This equals the reduced Hessian times N1/P1, since the
yy terms sum by the scale identity. Common positive moment scaling
and canceled open-cube factors preserve these comparisons. The exact
checker uses bordered minors and integer interval products. A negative
diagonal excludes a minimum. At a positive semidefinite matrix a
nonzero cross entry also forces a strictly positive yy entry. Hence
the surviving fixed-ratio blocks are positive definite, as claimed.

## Frozen evidence and resume point

- Certificate `certificates/interior-transverse-regularity-v1.json`.
  The successful run `experiments/output/audit-transverse-3/` exited 0
  in 51.84 s. Missing-leaf and reversed-sign controls are included.
- The low-S replay excluded all 167 mixed leaves. Of 15,407 common
  leaves intersecting the low strip, 6,229 passed positive radial
  curvature and one used nonzero cross curvature. All others were
  excluded. These are partition counts, not parameter volumes.
- Replay inputs in `experiments/output/` are `coupled-mixed-20.json`,
  `coupled-common-20.json` and `radial-last-five-v3.json`. The replay
  reconstructs the polynomials from the physical loss and checks all
  dyadic accounting. Only v3 is valid. The unversioned last-five file
  interchanged d and S, and v2 used a fixed-depth sparsity cutoff.
  Both are retained as failed evidence. Do not use either for proof.
- The initial `coupled-interiors-20/` run exited 0 in 177.54 s.
  Its 8,231 mixed and 16,356 common non-polynomial leaves are raw
  search inputs, not a current count of singular candidates. Logs in
  each run directory include events, resource samples, stdout, stderr
  and completion. No calculation was left running at this checkpoint.

**Next task, deferred by user.** Use the single kernel pivot n_d=1
in `strict-interior-singularity-tests.md`. Impose zero determinant and
zero directional cubic, then use the transverse inverse for the reduced
quartic and compare surviving candidates against feasible competitors.
Keep zero quartic and all open-face limits. Mixed needs only S>=7/16.
Common still needs the whole sparsity interval. The isolated seam
counterexample and universal finite-fiber proof remain established.
