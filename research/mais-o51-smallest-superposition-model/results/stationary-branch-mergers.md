# Repeated stationary roots and local branch mergers

**Verified, 2026-12-22.** In the strict chambers the physical model has
triple roots of the profiled stationarity equation. Nearby double roots
merge pairs of branches. The four certified examples and their local
branches all lose to an axis. None proves a global branch merger.

Use the variables of strict-interior-singularity-tests.md, in particular
the original weak deficit k, with fixed S and varying relative importance
w and normalized penalty L. Let J be the physical loss, z=(T,h,k),
R=J_zz and n=(1,y,i,j) the null vector in coordinates (d,z). The earlier
contraction boxes give exact roots with R positive definite. Let
φ(d,w,L)=J(d,z(d,w,L),w,L) using the local solution of J_z=0. Put
g=φ_d and b=J_znn. Subscripts n denote constant directional derivatives.
At each cusp g=g_d=g_dd=0. Differentiating J_z=0 gives z_d=n_z,
z_dd=-R⁻¹b and z_p=-R⁻¹J_zp for p=w,L. Hence

    g_ddd = J_nnnn - 3 bᵀR⁻¹b,
    g_p = J_np,       g_dp = J_nnp - bᵀR⁻¹J_zp.

The terms with derivatives of n in g_dp vanish by the kernel equation.
For the physical penalty g_L=-4y/T³. With Δ=g_w g_dL-g_L g_dw,
the interval replay proves g_L>0 and Δ>0 at all four roots. The
nonzero fourth derivatives below make the multiplicity exactly three.

| S | weak chart | sign of g_ddd | side with three stationary branches |
|---|---|---|---|
| 62343/100000 | common | + | higher w |
| 31451/50000 | common | + | higher w |
| 33727/50000 | common | + | higher w |
| 4/5 | mixed | − | lower w |

Indeed solve g=0 for L=Λ(d,w). At the root Λ_d=Λ_dd=0,
Λ_ddd=-g_ddd/g_L and Λ_dw=Δ/g_L²>0. The fold equation Λ_d=0 therefore
defines w as a function of d with a strict nondegenerate extremum,
of second derivative -Λ_ddd/Λ_dw. On the indicated side, for w close
enough, two simple extrema of Λ bound a nonempty open interval of
penalties with exactly three nearby stationary points. At either endpoint
there is a double root and a simple root. On the other side Λ is locally
monotone. The count is local, with parameters restricted to the implicit
function neighborhood. Transverse positivity and g_d=-g_L Λ_d give two
outer minima and a middle saddle in common, and two outer saddles and a
middle minimum in mixed. The strict axis gap persists by continuity.

The common pair also has a unique local equal-value penalty between the
folds. At one endpoint integrate g between the simple and double roots.
It has constant nonzero sign in the intervening open interval. At the
other endpoint this sign reverses, so the outer value difference changes
sign. Its penalty derivative is the integral of g_L>0 between the outer
roots, since g vanishes at both. This is a local tie above a feasible axis.

The replay derives physical derivatives directly from chamber_loss,
substituting the reconstructed penalty only after differentiation.
It bounds bordered determinants over the four existing rational boxes,
checks the fourth signs and rejects a duplicate parameter column as
evidence of transversality. The original existence and Hessian proofs
are inherited from interior-cusp-examples-v1.json and
common-positive-cusps-v1.json. Reproduce by calling
audit_stationary_mergers.run() from experiments with assertions enabled.
See certificates/stationary-mergers-v1.json and the instrumented log
directory experiments/output/stationary-mergers-1.
