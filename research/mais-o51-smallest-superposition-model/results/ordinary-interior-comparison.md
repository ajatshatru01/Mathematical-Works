# Ordinary interior singularity comparison, 2026-12-22

**Verified partial exclusions.** Assume 0<S<1, positive importances and
strictly positive penalty. Order by magnitude and divide loss and penalty
by the strong feature's importance. Let w be the relative weak importance.
Use d=|weak|/|strong| in (0,1), t=|w1 w2|, T=1/t, x=-log d.
The normalized biases (physical biases divided by t) are 1-h and either
1-dk (common/common) or (1-d)k (mixed-weak), with 0<h,k<1.

* Mixed-weak has no singular global winner for 0<S<=13/25.
  The part below 7/16 follows from interior-transverse-regularity.md.
* At any stationary point in these open charts, d>4(1-S)/(9-S)
  in common/common and d>(1-S)/(1+S) in mixed-weak.
* In common/common no global winner lies within closed sup-norm distance
  1/1000 of either segment joining consecutive rows of the following
  table. The coordinates are exact terminating decimals.

| S | d | h | k |
|---|---|---|---|
|0.62343|0.74994|0.83678|0.96187|
|0.62902|0.79998|0.83112|0.92977|
|0.67454|0.80001|0.86141|0.98418|

This covers the three positive-penalty common examples in
strict-interior-singularity-tests.md, including their full contracted
root boxes. It does not assert that the intervening shapes are stationary.

## Loss identities and comparisons

Write q=1-S and v=q/3-q²/4. In each chart take A_i to be the squared
moment of (a_i X-Y+b_i)_+ and B_i its signal derivative, where the two
signals are 1/d,d and b_i denote normalized biases. The loss at scale t
is (1+w)q/3-t(B1+wB2)+t²(A1+wA2+2L) with rescaled penalty L.
Set H,J=A1_b,B1_b and K,N=A2_b,B2_b. Use X,Y for the x derivatives of
A1,B1 and U,W for those of A2,B2 at fixed normalized biases. All these
moments and derivatives may be multiplied, after differentiation, by
the same 12d² in the integer code, with corresponding scaling of constants.
The equations below use unscaled moments.

Bias stationarity gives T=K/N and E=NH-KJ=0. The signal integrals give
J,N>0. To check the curved bounds put d=r times the claimed lower bound.
For 0<r<=1 the cleared E is strictly positive. The replay checks numerator
and denominator separately with integer Bernstein coefficients, including
the r=1 face. The respective numerator degrees in (S,r,h,k) are
(8,5,3,3) and (8,5,3,2). Nonnegative coefficients with at least one
positive coefficient suffice on an open cube by positivity of the basis.
The same test on each included face handles closed endpoints.

The strict signal signs at a global winner give P=KY-NX>0, R=NU-KW>0.
Ratio stationarity gives w=P/R. Scale stationarity then gives

    4L = T(B1+wB2)-2(A1+wA2)
    V = (1+w)q/3-(B1+wB2)/(2T).

Consequently K(RB1+PB2)-2N(RA1+PA2)>0 and the two gaps

    2K((P+R)q/3-Zv)-N(RB1+PB2),   Z=P,R

must both be nonpositive. They compare V to wv and v after multiplication
by 2KR>0. Either strict violation excludes ties too. The common tube
replay proves the first gap positive on five closed rectangles. Each
encloses its recorded dyadic subsegment enlarged by 1/1000 on each side.
The checker also verifies the change from the older weak deficit to k
by interval division by d.

## Mixed strip certificate

For 7/16<=S<=13/25 the root is the entire remaining open shape cube.
Split d,h,k,S cyclically, retaining internal faces. The exact prefix
partition has 555 leaves excluded by the bias equation, penalty or axis
tests and 882 leaves covered by nine determinant rectangles. A separator
adds a rational multiple of E to an inequality on the common Bernstein
degree grid. The two tables may have different positive scales and
positive open factors removed because E vanishes. Floating proposals
play no role after integer sign verification.

For the determinant use T²(J_loss-V) at stationarity and coordinates
(x,delta T/T,b1,b2). For a single feature, after multiplication by N,
the nonzero block entries in order xx,xy,yy,xb,yb,bb are

    N A_xx-K B_xx, -K B_x, K B, N A_xb-K B_xb, -K B_b, N A_bb-K B_bb.

The yy entry is allocated using the summed scale equation. Weight the
two blocks by R,P respectively and divide their separate bias rows by
R,P. The determinant changes by a positive factor only. The Hessian is
congruent up to positive scale to the physical Hessian at this critical
zero. The replay expands all 24 permutations, removes positive factors,
decodes each leaf independently and verifies a strict determinant sign
on every closed hull. No vanishing determinant survives. This argument
does not exclude regular winners. The audit rejects missing leaves and
opposite determinant signs and shares the scalar loss and low-degree
Bernstein routines with the producer.

## Remaining ordinary kernel test

By transverse regularity a singular winning Hessian has rank three,
and the null vector can be normalized by dx=1. In ordinary_cubic_map.py
the radial Schur numerator A is positive, the negative cross numerator
is F, and the relative T velocity is F/A. The two bias rows determine
the bias velocities. Then d'=-d, h'=-b1', and k'=k-b2'/d in common or
(b2'-dk)/(1-d) in mixed. Differentiating the stationarity equations
along this kernel leaves the reconstructed T velocity unchanged and
gives w'=L'=V'=0. In particular E'=0. Thus differentiating the cleared
determinant in the lifted direction on E=det=0 agrees up to nonzero
scale with differentiating the physical determinant at fixed parameters.
The derivative of a removed factor contributes zero there. The adjugate
of a symmetric rank-three Hessian is a nonzero multiple of nnᵀ for its
kernel vector n. Jacobi's formula therefore gives the necessary zero
directional cubic. All five earlier root boxes pass the compatibility
controls. These controls alone do not certify absence.

**Unverified model-wide question.** Mixed S>13/25 and common throughout
0<S<1 outside the proved exclusions still need comparison. The separate
depth-20 determinant/cubic screens left 7,089 mixed and 15,348 common
paths before the new regional certificates. These are overlapping
intervals of possible signs, not root counts or the current frontier.
The 11/20 exploratory strip stopped at its planned node budget with
seven queued nodes and 1,080 deferred leaves. No conclusion uses it.
The next decisive step is to contract E before bounding determinant and
cubic jointly. The bias derivative signs checked by ordinary_ratio_bound
make K/N strictly monotone in k, decreasing in common and increasing in
mixed. At fixed S,d,h bracket its unique possible root by endpoint
comparisons. Retain zero quartic, seam limits and axis ties.

## Reproduction

With assertions enabled, use a fresh research copy and fresh log
directories. From experiments, call audit_ordinary_partition.audit_partition
with string argument 13_25 and audit_ordinary_bounds.run() to replay
without overwriting frozen certificates. The first reads mixed-joint-13_25.json
and ordinary-det-partition-13_25.json from output. Regenerate those in
order with mixed_joint_strip.py 13_25 12000 and ordinary_det_partition.py
13_25 40. For the curved and tube proofs use ordinary_ratio_bound.py,
ordinary_common_bridge.py and audit_ordinary_bounds.py. Each main entry
requires its destination to be absent. For optional kernel controls run
nonaffine_schur.py mixed common, ordinary_cubic_map.py and
ordinary_kernel_controls.py in that order with fresh destinations.

The decisive logs are under experiments/output/audit-partition-52 and
experiments/output/ordinary-bounds-audit-1. Each run uses
solver/run_instrumented.py with --interval 5, separate events.jsonl,
stats.jsonl, stdout.jsonl, stderr.log and completion.json. Python 3.13.4,
SymPy 1.14.0 and the FLINT version recorded in the strip certificate were
used. The smaller 1/2 strip certificate is retained as a cross-check.
