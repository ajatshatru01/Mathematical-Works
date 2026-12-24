# New strict-interior exclusions, 2026-12-22

**Verified by exact and outward-rounded replays.** Suppose both
importances and the penalty are positive. At a global winner of unequal
nonzero magnitudes, the physical Hessian is nonsingular in either of
these cases, with either original feature ordering.

* Strict mixed-weak and 0 < S ≤ 3/4.
* Strict common/common and 0 < S ≤ 9/32.

The earlier lower bands are proved in ordinary-interior-comparison.md
and common-low-fourth-order.md. Their upper bounds are 13/25 and 1/32
respectively. The new checks are as follows. Counts refer to proof
leaves within the new band or within the indicated surviving partition.

| Weak chamber | Closed S band | Proof | Leaves | Audit log |
|---|---|---|---:|---|
| mixed | [1/2,9/16] | m16 | 1063 | audit-mixed-16 |
| mixed | [9/16,5/8] | m18 | 1836 | audit-mixed-18 |
| mixed | [5/8,11/16] | m20 | 3500 | audit-mixed-20 |
| mixed | [11/16,3/4] | m22 | 8677 | audit-mixed-22 |
| common | [1/32,1/16] | c01 | 1785 | audit-common-01 |
| common | [1/16,3/32] | c02 | 744 | audit-common-02 |
| common | [3/32,3/16] | c36 | 1921 | audit-common-36 |
| common | [3/16,9/32] | c69b | 9443 | audit-cross-common-69 |

## Coverage and mixed determinants

The bits of a path bisect d,S,h,k cyclically, with d the smaller
magnitude divided by the larger. Use the coordinates in
interior-transverse-regularity.md. A prefix-free set with total dyadic
mass one partitions the cube. At either S endpoint a box approaching
from inside includes the endpoint since only external unit faces can be
open. Equivalently approximate a boundary point from inside the band
and use finiteness of the cover. All replays reject an omitted leaf.

The mixed checker reads the flattened tree, verifies that any skipped
box has no interior overlap with the strip, and checks every other
leaf directly. The bias, penalty, signal and axis tests use the
inequalities of ordinary-interior-comparison.md. A rational multiple of
the cleared bias equality on the same Bernstein grid may be added to
each inequality. Both nets share a common degree and their common
positive change of scale under subdivision preserves the separator.
The checker rebuilds the physical determinant by summing permutations,
independently of the Schur polynomial search. Its initial integer
Bernstein table on the dyadic hull uses binomial translation. Divide
every entry by one positive integer and enclose each quotient between
its floor and ceiling. All magnitudes are at most 2^59. Each midpoint
subdivision averages two entries with outward integer rounding, with
no 64-bit overflow. A strictly positive lower net or strictly negative
upper net excludes a singular Hessian. Both signs are permitted because
only singular candidates are being tested. A reversed sign is rejected.

For m22, 3,306 leaves require the scalar argument below. The same
cross-weighted formulas apply with the weak mixed moment and normalized
bias (1-d)k. In that chart k'=[(J2 y-U2)/Z2-dk]/(1-d). The first
derivative of the reconstructed ratio of importances vanishes along
the kernel in both charts. The search and replay interchange the two
scalar implementations on this band. The entire proof tree was checked
with the physical-loss derivative implementation in audit_mixed_hybrid.

## Common stationary tests

These start from the audited low-S portion of
interior-transverse-regularity-v1.json. The only surviving parent
reasons are positive radial curvature and a nonzero cross entry.
All descendants are checked and the union with the untouched parent
leaves must still partition the cube. For c69b the checker subdivided
some leaves again, yielding 10,021 checked terminal cells. The fourth
variation, when used, is the independent multinomial replay in
common-low-fourth-order.md. No sign test discards a zero quartic.

For each feature write M for its squared moment and B for the signal
derivative, with x=-log d and normalized physical bias b. Put
D=M_b, N=B_b, T=D/N, σ=+1 for strong and -1 for weak. Differentiate
at fixed b before substituting b=1-h or 1-dk. Suppress the common
moment scale 12d². Define

    p = σ(T B_x - M_x),  Z = M_bb - T B_bb,
    U = M_xb - T B_xb,   J = T N.

At a winner N,Z,p are strictly positive. Both features must give the
same T, and the weak relative importance is p1/p2. In coordinates
(x,δT/T) the bias-eliminated scalar block has entries

    A = M_xx - T B_xx - U²/Z
    B0 = -T B_x + UJ/Z
    C = T B - J²/Z.

The radial terms here are allocated by summed scale stationarity.
For each scalar quantity l the aggregate can be formed as
l1/p1+l2/p2 or as p2 l1+p1 l2. The second avoids dividing by a
possibly small signal. The code normalizes both p and l in the second
form by the same positive q=1-S. Either convention preserves signs and
the null direction. In particular the aggregate of T B-2M must be
positive. The aggregate of 2qT/3-B must be at most the aggregate of
2Tv on either single feature, zero on the other, where v=q/3-q²/4.
These are exactly the two axis comparisons.

Use A,B0,C now for the aggregate. Negative diagonal or negative
quadratic form excludes a minimum. A nonzero determinant excludes
singularity, including when tested as

    C[A+2u B0+u² C]-(B0+u C)²

for any fixed center u. Otherwise at a singular winner C>0 by transverse
regularity. Set y=-B0/C. The kernel velocities are d'=-d,
h'=(U1-J1 y)/Z1 and k'=k+(U2-J2 y)/(d Z2).
Differentiate the scalar quadratic forms A+2y B0+y² C with y fixed
along these velocities. Their aggregate must vanish. Indeed, the
kernel differentiates stationarity to zero, so both reconstructed T
velocities agree with Ty and the relative importance derivative
vanishes. The scale allocation therefore also differentiates correctly.
Any common positive scaling contributes a multiple of the zero kernel
quadratic form. Thus this derivative equals the directional cubic up
to positive scaling. This also explains why c69b may freeze the two
cross weights when differentiating. Strict nonzero cubic excludes a
smooth local minimum by the two-sided Taylor test.

## Enclosure and checks

For each rational scalar p/q0 on a dyadic box, translate to centered
variables in [-1,1]. With a=p(0), b=q0(0), let g be the linear
coefficients of bp-aq0. Form the exact integer remainder

    R = b²p - q0(ab+g·u).

Bound it and its partial derivatives by the sum of absolute coefficients
away from the constant term. The affine approximation is
(ab+g·u+R/q0)/b² and the gradient uses the quotient rule on R/q0.
Only interval denominators strictly away from zero are used. For
products, the full product of the two linear deviations is put in the
error interval. On the bias equality E=0 any multiple of E may be
subtracted before bounding. A half of the k interval may be discarded
only if the resulting bound on its centered coordinate is strictly on
the other side of zero. Denominator uncertainty calls for refinement.

The search uses the physical loss coefficients. The replays differentiate
the chamber moments directly and use separate Taylor arithmetic at
224-bit Arb precision. They share the physical moment library, earlier
transverse theorem and path accounting. The mixed checker and common
checker use different exclusion tests. The five known nonglobal singular
examples serve as search controls. The universal conclusion relies on
the checked covers, not the examples or the exploratory screening grids.

## Replay

From experiments with assertions enabled, use audit_mixed_band.audit
on m16, m18, m20, audit_mixed_hybrid.audit on m22,
audit_joint_band.audit on c01, c02 and c36,
then audit_signal_free.check on c69b. The functions return reports
without overwriting the original files. Input names are
output/mixed-band-proof-IDENTIFIER.json, output/common-joint-IDENTIFIER.json
and output/cross-c69b.json. Corresponding reports are in certificates
as mixed-band-IDENTIFIER-v1.json or common-band-IDENTIFIER-v1.json.
The instrumented CLI main entries require fresh report destinations.
The log directories above are under experiments/output and include
events, two-second process statistics, stdout, stderr and completion.
check_singular_bands.run() verifies the hashes and interval joins and
rejects three false coverage claims. See ordinary-band-joins-v2.json.
This last check is separate from the mathematical replays.

**Open.** The complementary strict interiors still require a global
comparison outside the other proved shape exclusions. The seam winner
is outside both strict chambers. No assertion about its absence follows.
