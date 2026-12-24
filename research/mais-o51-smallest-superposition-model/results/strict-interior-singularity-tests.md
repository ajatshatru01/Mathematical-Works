# Strict-interior singularity tests

**Checkpoint update.** `interior-transverse-regularity.md` closes the
kernel-normalization gap described below. The [final chamber proof](intermediate-singularity-bands.md)
excludes the ratio-changing case globally as of 2026-12-23.

**Status, 2026-12-21.** Exact examples of nonglobal interior singular
points, including strict local minima. Occurrence among global winners
remains unresolved in each strict chamber. All global fibers are finite
by `finite-minimizing-fibers.md`.

Use d=1/a, T,h,k,C,w as in the non-affine part of the finiteness proof.
Put F=CT²+A1+wA2-T(B1+wB2). At the candidate set L=-F/2 and
V=(1+w)q/3-C. Thus F+2L=T²(J-V). At a stationary point of F the
change of coordinates and positive scale factor preserve Hessian
inertia and strict local minimality. Use the open chart tests
0<d,h,k<1, k<d for common and k>d for mixed, and T,w>0.

In variables (d,T,h,k) solve the four gradient equations, the four
kernel equations Hn=0 for n=(1,y,i,j), and D³F[n,n,n]=0. The latter
is necessary at a smooth singular minimum. The nine unknowns are
d,T,h,k,w,C,y,i,j at fixed S. Clearing positive d powers is harmless.
For the examples the transverse block R in (T,h,k) is positive definite
by its leading minors. Hence the kernel is exactly one-dimensional.
With b the three transverse components of D³F[n,n,-], the reduced
quartic is D⁴F[n,n,n,n]-3 bᵀR^{-1}b. This follows by substituting
the transverse correction -R^{-1}b times half the squared displacement.
The check multiplies by the positive d^12 det R. A positive quartic
gives an isolated strict local minimum by the implicit function theorem
and transverse convexity. A negative one excludes local minimality.

| Weak chamber | S | Sign of L | Reduced quartic | Exclusion |
| --- | ---: | --- | --- | --- |
| common | 7/25 | negative | positive | outside penalty domain |
| mixed | 4/5 | positive | negative | saddle, also above an axis |
| common | 62343/100000 | positive | positive | above both axes |
| common | 62902/100000 | positive | positive | above both axes |
| common | 67454/100000 | positive | positive | above both axes |

The exact roots use the rational boxes and diagonal rescalings in
`certificates/interior-cusp-examples-v1.json` and
`certificates/common-positive-cusps-v1.json`. Multiply each box
coordinate by its listed factor to recover the original unknown.
The recorded scaled penalty is d²L. Reproduce with
`experiments/verify_interior_cusps_v1.py` and
`experiments/verify_interior_cusps.py`. Rational contraction and
interval signs are decisive. Displaced proposals are rejected.

The bounded floating-point searches in `probe_interior_cusps.py`,
`trace_interior_cusps.py` and `probe_cusps_by_ratio.py` produced proposals
only. The fixed-S search used seed 7539 and 55 starts per slice. The
fixed-d search used seed 12671 and 80 starts per slice. Both used
double precision and a residual cutoff of 1e-8. The second found
positive-penalty common branches missed by the first. Neither search
enumerates all real roots. In particular the normalized kernel chart
does not handle a kernel entirely transverse to d. For exhaustive
exclusion one must allow other kernel pivots or establish transverse
regularity throughout the competitive locus, and exclude every surviving
root by feasibility, local tests or a strictly better competitor.
