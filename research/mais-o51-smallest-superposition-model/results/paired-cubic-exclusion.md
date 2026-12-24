# Paired directional cubic and the equal-magnitude face

## Scope and dependencies

Use the strict charts and positive parameters of strict-interior-band-audit.md.
The result concerns unequal nonzero magnitudes only. We retain that proof's
transverse regularity, stationary bias identities, positive signals and
necessary vanishing of the physical kernel cubic. All feature orderings
are allowed. The equal-magnitude face itself and activation interfaces
require their own theorems.

## Verified local exclusion rule

Write E=T1-T2. Let L_i be the three entries of the scalar Schur block
in the order A,B0,C, with the same positive normalization as p_i.
Put (A,B,C)=p2 L1+p1 L2, G=AC-B² and y=-B/C. We require a nonzero
denominator enclosure whenever a quotient is evaluated. Define

    V1 = (U1-J1 y)/Z1
    V2 = k+(U2-J2 y)/(d Z2)                    (common)
    V2 = ((J2 y-U2)/Z2-d k)/(1-d)             (mixed)
    R_i = -d ∂d L_i + V_i ∂u L_i              (u=h or k)
    W = p2 R1 + p1 R2
    F = W_A + 2 y W_B + y² W_C.

All partials act on scalar entries only. The velocity, weights and kernel
slope are frozen in constructing R_i. At a singular global minimum in
these charts E=G=F=0 by the physical derivative argument in the band
audit. Further differentiation of F as a function of the shape variables
must now include all the factors, including the weights and slope.

### Correlated derivative enclosures

For a local rational entry P/Q on a centered unit cube write b=Q(0),
a=P(0), g=b grad P(0)-a grad Q(0), R=b²P-Q(ab+g·u).
R has no constant or linear terms. Let L be the degree-one part of
the partial derivative R_i. Direct differentiation gives

    ∂i(P/Q) = g_i/b² + L/b³
              + [R_i-L-L(Q-b)/b-(R/Q)Q_i]/(b² Q).

The search bounds the bracket using absolute coefficient sums. The
independent replay first forms the integer polynomial b R_i-Q L.
Both keep the linear dependence on the same four unit coordinates
through the two features, with the missing bias coordinate set to zero.
The derivatives are scaled back by the reciprocal coordinate radii.
Pairing the two R vectors before evaluating at y preserves cancellation
of first-order terms. For division U/V with midpoint m of V and any
constant t, use t+(U-tV)/m+(U-tV)(m-V)/(mV). At E=G=0 a strict
sign of F-αE-βG suffices for any constants α,β. Two-column elimination
only proposes such constants. The residual is always bounded again.

**Verified.** All 154 original depth-36 paths in cross-c910.json pass
the cubic test individually, without subdivision or a determinant
multiplier in the independent replay. The checker rejects an omitted
path and fails to exclude the known common singular example when
testing the cubic alone. See paired-cubic-154-v1.json.

### Removing the symmetric zero

For common/common the expressions extend to d=1 wherever denominators
remain nonzero. At (S,1,h,h) both physical biases are 1-h. Swapping
features reflects x=-log d to -x. Thus T and the signed positive
signals agree, the A,C entries agree and the B entries are opposite.
Consequently E=0 and y=0 there. With that slope the two physical bias
velocities are opposite, since U changes sign and Z is unchanged.
In particular the weak physical bias derivative is k-d V2 at d=1.
The directional derivatives of the two A entries are opposite, so
F=0 identically on this diagonal. This uses no stationarity of the
sum on the diagonal.

Hold S,h fixed and integrate from (1,h) to (d,k) in the d,k plane.
Denote averages of partial derivatives along this segment by bars.
With δ=1-d>0, the equality E=0 implies

    (k-h)/δ = bar(E_d)/bar(E_k)
    F/δ = -bar(F_d) + bar(F_k) bar(E_d)/bar(E_k).

Enclose the segment in the product of the d interval ending at one
and the interval hull of the h and k coordinates for the weak input.
All denominators, including the interval for E_k, must exclude zero
on this hull. Each partial lies in its interval throughout, so the
averages lie in those same intervals. No division by an interval
containing δ=0 occurs. The search propagates both derivatives separately.
The replay propagates the direction (-1,bar(E_d)/bar(E_k)) through
the whole expression using degree-one coefficients of Arb polynomials.
The scalar second partials follow by differentiating Q(R/Q)=R twice.
Only a strictly signed bound excludes an unequal-magnitude solution.

## Verified band

For all positive importances and penalties, singular global winners
of unequal nonzero magnitudes in strict common/common are excluded
on the closed strip 9/32 ≤ S ≤ 5/16. The independent replay of
11,489 leaves includes 272 divided differences, 3,357 cubic signs
and 62 joint exclusions. The parent supplies the remaining parts of
the partition. A missing leaf and a reversed diagonal sign were
rejected. Joining to strict-interior-band-audit.md now gives
0 < S ≤ 5/16. See certificates/common-band-c910-v1.json.

## Verified mixed-weak band

Under the same hypotheses, strict mixed-weak has no singular global
winner for 3/4 ≤ S ≤ 13/16. This includes the sparsity of the known
seam example but excludes the seam itself by definition. Together with
the prior bands this gives 0 < S ≤ 13/16. The flat proof contains
47,555 leaves, of which 41,764 use scalar tests, 1,902 use the physical
determinant and 3,889 use polynomial feasibility or objective tests.
The partition also contains 12,760 paths outside the strip. The
integer Bernstein and objective checks are those described for m22
in strict-interior-band-audit.md. The scalar search uses direct moment
derivatives and the replay uses the alternative normalized implementation.
For paired proposals the replay uses the independent derivative
construction above with the mixed velocity. The entire set of scalar
paths is split into consecutive batches of 18,396, 6,604, 10,000 and
6,764 in the flat proof's stored order. Each batch has a digest of
the sorted path and reason pairs. The first three were replayed while
the search was running. The final audit checks their digests and
checker source, replays the fourth and verifies the complete partition.
It rejects a missing leaf and reversed determinant sign.

The proof is mixed-band-proof-m24a.json with report
mixed-band-m24a-v1.json. Run audit_mixed_batches.audit("m24a")
to recompute all four batches. Its CLI uses the three saved reports.
The logs are mixed-increment-0, mixed-increment-1, mixed-increment-2
and audit-mixed24a. The earlier search logs are band-mixed-24,
tensor-mixed-24, fast-mixed-24, tail-mixed-24, mixed-restart24a
and merge-mixed24a. The first tail run stopped at its announced
36,000-node budget. The restart included all 81 depth cutoffs, four
queued paths and 1,445 untouched roots. It finished with an empty
queue and no cutoffs.

Run check_paired_joins.run_extended() for the earlier joins, hashes
and negative coverage controls. See ordinary-band-joins-v3.json
and the paired-joins-v3 log. This last check verifies the joins only.

**Unverified.** Universal exclusion above 5/16 in common/common and
above 13/16 in mixed-weak remains open outside prior shape exclusions.
No extrapolation of the divided-difference sign is used.

## Reproduction

From experiments use paired_cubic.py pilot1 40 4000 and then
paired_cubic.py full910 44 28000 on the frozen cross-c910.json input.
Use diagonal_cubic.py 910a on the second output. These commands require
fresh output destinations. For a read-only replay call
audit_paired_cubic.verify() and audit_diagonal_band.audit() with
assertions enabled. The latter reconstructs the transverse parent
partition, adds the old and new leaves, and requires a complete
prefix-free cover. The searches and checks share the chamber moment
library and path convention. The replay constructs the differential
expressions directly from the moments. Logs under experiments/output
are paired-pilot1, paired-audit1, paired-full910, diagonal-910a and
audit-diag-910a. Each uses the instrumented runner at two-second
sampling intervals with separate events, statistics, stdout, stderr
and exit status.
