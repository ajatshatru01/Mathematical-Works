# Complete singularity exclusion in both strict chambers

**Verified computational theorem, 2026-12-23.** For every real
0<S<1, positive importances and strictly positive penalty, every
non-axis global minimizer of unequal magnitudes in strict common/common
or strict mixed-weak has positive definite physical Hessian.
The chambers are smooth and the Hessian at a minimum is positive
semidefinite, so excluding singularity suffices. This covers either
assignment of the larger magnitude and allows global ties.

See the [final join](#final-verified-join), the
[sparse bounds](sparse-corner-exclusions.md) and the
[coverage certificate](../certificates/hybrid-join-complete.json).
Earlier partial scopes below describe the proof in construction order.
The result is specific to strict interiors. The
[mixed/common interface example](singular-interface-winner.md)
has nullity one and remains a genuine global minimum.

## First verified strip

For unequal nonzero magnitudes, both positive importances and a
strictly positive penalty, the physical Hessian of a global winner
in strict common/common is nonsingular on 5/16 ≤ S ≤ 11/32.
Together with paired-cubic-exclusion.md this covers 0 < S ≤ 11/32.
The proof is invariant under relabeling. It leaves the activation
interfaces to their own tests.

The c1011 search started with 757 surviving transverse paths. Its
21,315 nodes produced 11,036 terminal paths. The independent check
rebuilt the scalar moments at 224-bit precision and refined leaves
as needed. An enclosure containing zero at a diagonal leaf triggers
subdivision. A strictly reversed sign fails the check. At a child
away from d=1 the ordinary tests are available again. Every split
retains both closed halves. This resolves the inconclusive diagonal
interval from the first replay. See common-band-c1011-v1.json.

## Checks and scope

The tests are those of strict-interior-band-audit.md and
paired-cubic-exclusion.md. The verifier reconstructs each leaf's
physical tests using audit_signal_free, audit_paired_cubic and
audit_diagonal_band. In particular the proposed reason alone is
never accepted. The ordered paths and proposed reasons are bound to
the replay by a SHA-256 digest. The final partition check rejects a
deleted leaf, checks the transverse parent hash and joins to the
audited endpoint in ordinary-band-joins-v3.json. The proof uses
the ordered variables S,d,h,k and split order d,S,h,k.

From experiments with assertions enabled, recompute the evidence
by calling audit_intermediate_leaves.replay("c1011", save=False)
and comparing its returned dictionary to output/validated-c1011.json.
Then call audit_intermediate_band.finish("common","c1011").
The latter validates the saved report and the partition. The generator
is joint_intermediate.py common 10 11 48 70000 c1011 in a fresh
output directory with the parent available. The successful log folders
under experiments/output are joint-c1011, review-c1011b and
audit-c1011-final. Resource sampling was independent at two-second
intervals with stdout, stderr, events and exit records.

The experimental native implementation was never compiled or run
and contributes no evidence.

## Further verified strips and sparse join

The same hypotheses apply throughout. The new continuous coverage,
including the earlier bands, is 0<S≤7/16 or 15/16≤S<1 in strict
common/common and 0<S≤27/32 in strict mixed-weak. For the additional
mixed near-axis exclusion see sparse-corner-exclusions.md.

| Chart | S interval | Proof | Terminal paths |
|---|---|---|---:|
| common | [5/16,11/32] | c1011 | 11,036 |
| common | [11/32,7/16] | c1114 | 27,164 |
| mixed | [13/16,27/32] | m26r | 61,214 |

For c1114 the 2,545 initial paths required 51,783 nodes. Repeat the
c1011 replay above with c1114 and use joint_intermediate.py common
11 14 48 240000 c1114 for search. Logs are joint-c1114, review-c1114
and audit-c1114-final. The mixed search resumed after a checkpoint
replacement error at 6,000 nodes. The resumed run used
resume_intermediate.py mixed 26 27 48 180000 m26. Its complete proof
is the flattened mixed-band-proof-m26r.json. Of its leaves 2,565
use polynomial tests, 1,050 use determinant signs and 57,599 use
physical interval tests. Replay audit_intermediate_leaves.replay
with m26r and save=False, compare against validated-m26r.json and
call audit_intermediate_band.finish("mixed","m26r"). This checks
the flattened tree without needing the interrupted search. Logs
include joint-m26, joint-m26r, assemble-m26r, review-m26r and
audit-m26r-final. Each final report is in certificates under
the chart name followed by -band-, the proof name and -v1.json.

## Accounting for the upper regions

The upper partition starts from the whole shape cube. Each outside
path is below the corresponding verified strip endpoint. Closed
children meet at included faces. For the polynomial and determinant
tests see strict-interior-band-audit.md. The replay reconstructs
the inequalities, verifies rational multiples of E, and recomputes
integer lower and upper Bernstein bounds for the determinant. It
rejects missing paths and reversed signs. The two generator steps
are upper_shape_partition.py common 14 uc14 followed by
upper_shape_det.py uc14, or mixed 27 um27 followed by the um27
determinant step. For a read-only verification use
audit_upper_partition.run with each name and compare with the
corresponding upper-partition report. Logs are upper-common-1,
upper-mixed-1, upper-det-uc14, upper-det-um27, audit-upper-uc14
and audit-upper-um27.

| Chart | Polynomial | Determinant | Corner | Diagonal | Unresolved |
|---|---:|---:|---:|---:|---:|
| common | 12073 | 1143 | 1089 | 3 | 1528 |
| mixed | 4604 | 196 | 559 | 0 | 1296 |

The corner and diagonal bounds are proved in sparse-corner-exclusions.md.
Run check_intermediate_joins.py and check_diagonal_join.py for the
hash and coverage checks. The logs are intermediate-joins-v1 and
diagonal-join-v2. The joins reject an extended endpoint, an omission,
and a falsely assigned corner or diagonal. These checks assume the
component replays. The upper common paths with S index 30 or 31
remaining after the corner all have d index 31, precisely the range
of the diagonal proof. Thus no gap remains at or above 15/16 there.

**Unverified.** The residual lists in intermediate-frontier-v2.json
are covers of possible exceptions. Each 20-bit path specifies d,S,h,k
by reading every fourth bit starting at positions 0,1,2,3 respectively.
Index i means the closed interval [i/32,(i+1)/32]. The conventions
are h=1-b_s/t and k=(1-b_w/t)/d in common or b_w/(t(1-d)) in mixed.
A path can overlap previous local exclusions or the analytic tail in
sparse-singular-cutoff.md. Counts measure neither volume nor runtime.
No interior singular winner is inferred from an unresolved path.

## Extended corner join

**Verified.** The expanded boxes of sparse-corner-exclusions.md
eliminate common/common at d≤1/8 throughout the domain. In mixed-weak
the new results for S≥27/32 handle d≤1/8 and d≥15/16. The lower S
band covers those ratios as well. The replay check_extended_join.py
checks certificate hashes, both charts and exact dyadic containment
against the v2 lists. It rejects an omitted path and an invalid
reassignment. The report intermediate-frontier-v3.json, log
extended-join-v3, records 1,291 common and 820 mixed paths after
removing 237 and 476 paths respectively. These are unresolved
covers, with no assertion that any such point is singular.

## Verified high-S joins

The two contracted panels of sparse-corner-exclusions.md cover every
remaining v3 common path of S index at least 28 and every remaining
mixed path of S index 31. Run check_contracted_join.py to verify the
hashes, endpoints and containment, including negative controls. See
intermediate-frontier-v4.json and contracted-join-v4. This leaves
1,278 common paths in 7/16<S<7/8, 1/8<d<1 and 726 mixed paths
in 27/32<S<31/32, 1/8<d<15/16. The open endpoints follow from the
closed adjacent certificates. The v4 lists deliberately retain the
boundary faces for further subdivision.

## Complete strict mixed-weak exclusion

**Verified computational theorem.** For 0<S<1, either ordering of
positive importances and positive penalty, no global minimum with
unequal nonzero magnitudes in the strict mixed-weak interior has
singular physical Hessian. Since these are smooth minima their
Hessians are positive definite. This statement does not extend to
activation interfaces.

The lower bands cover S≤27/32. The v4 contracted join covers
S≥31/32. For the remaining interval the corner and diagonal tests
cover d≤1/8 and d≥15/16. Between these two ratios use the five
closed panels below. All have 1/32≤q≤5/32, a in [29/100,32/27],
W in [0,1]. The coordinate change and necessary conditions are
those of the contracted physical panels in sparse-corner-exclusions.md.
The axes, positive signals, bias stationarity and chamber checks are
necessary even at a tie. No assumption on uniqueness enters the test.

| Name | 32d range | Visited | Verified leaves |
|---|---|---:|---:|
| mix48 | [4,8] | 129721 | 64861 |
| mix816 | [8,16] | 99611 | 49806 |
| mix1624 | [16,24] | 29073 | 14537 |
| mix2428 | [24,28] | 19615 | 9808 |
| mix2830 | [28,30] | 18873 | 9437 |

From experiments use physical_strip.py 1 INDEX NAME LIMIT for indices
0 to 4 in table order. Limits were 180000 for the first two and
240000 for the rest. All searches exhausted their trees. Run
audit_physical_strip.review(NAME) with assertions enabled to reproduce
the 256-bit derivative and interval replays from each saved tree.
The independent binomial derivatives use the same Laurent evaluator
and interval tests. Each replay rejects a missing leaf and reversed
derivatives. The final check_mixed_complete.py validates all five
hashes and rectangular joins, rejects a dropped panel, altered q
endpoint and shortened d interval, and checks that every one of
the 726 remaining v4 paths lies within a verified panel. The v5
report intermediate-frontier-v5.json has no remaining mixed paths
and retains all 1,278 common paths. The logs are strip-mix-L-R
with the tabulated integer endpoints L,R, physical-review-NAME
and mixed-complete-v5. There were 148,449 terminal paths in total.

## Common/common continuation from the v5 partition

**Verified through 21/32.** Restrict the remaining common paths by
their S index in [14,21), separating d indices below 16 from the rest.
Run check_common_frontier.py through21 low14a low1518 low1821 h14
h1518 h1820 h20. The join (log frontier-join-through21) checks 21,724
leaves over 726 parent paths. For each parent separately the suffixes
are prefix-free with total binary measure one. Both children include
the split face. The join rejects a missing leaf and an altered claim
and checks that the input groups are disjoint subsets of the v5 list.
The lower closed bands and the v5 upper partition supply the other
paths of this S range. See common-frontier-through21.json.

The lower d search uses frontier_paired.py with arguments LO HI low
NAME BUDGET 52. The upper d search uses hybrid_common.py LO HI high
NAME BUDGET 48. The interval is [LO/32,HI/32]. The first three lower
groups use (14,15,low14a,16000), (15,18,low1518,65000) and
(18,21,low1821,75000). The upper groups use (14,15,h14),
(15,18,h1518), (18,20,h1820) and (20,21,h20), each with 40000
nodes allowed. Logs are paired-NAME or hybrid-NAME and verified-NAME.
For a read-only replay use audit_intermediate_leaves.replay for low
and audit_hybrid_common.replay for high with NAME and save=False.
Compare each returned report with output/validated-NAME.json.
Replays use physical chamber derivatives and the paired cubic
argument of paired-cubic-exclusion.md, with additional subdivision
when required. These seven groups require no direct fourth tests.

## Completion of the smaller-ratio subtrees

**Verified.** The other two low groups are (21,24,low2124,90000)
and (24,26,low2426,48000). Resume each using resume_paired_frontier.py
NAME NAMEb 95000 52. The completed trees contain 52,012 and 37,609
leaves. Replay them with audit_intermediate_leaves.replay as above.
The additional log prefixes are resume- followed by the original name
and verified- followed by the resumed name. The replay needs only the
final trees. It does not rely on the search checkpoint history.

Run check_common_frontier.py small-ratios low14a low1518 low1821 h14
h1518 h1820 h20 low2124b low2426b to check the union. The report
common-frontier-small-ratios.json and log frontier-join-small-ratios
record 111,345 leaves covering 1,105 of the 1,278 v5 parents.
The 173 remaining parents have S indices 21 through 27 and d indices
at least 25, so any remaining exception must have d≥25/32.

## Verified join through 3/4

The high group h2124 used hybrid_common.py 21 24 high h2124 70000
48. All 94 parents closed with 8,942 leaves. Recheck with
audit_common_stream.replay("h2124",save=False) and compare with
validated-h2124.json. The physical checker loads both methods before
reading the growing proof. It recomputes each terminal exclusion
and saves a digest of the checked prefix. A final report alone
is insufficient without binding the input and checking coverage.

Run check_common_completion.py through24 h2124 for the coverage,
hash and corruption tests. The log folders are hybrid-h2124,
verified-h2124 and hybrid-join-through24. The checkpoint
hybrid-join-through24.json has 79 remaining common parents.
Together with the earlier certificates this excludes ordinary
singular global winners in both chambers for 0<S≤3/4.

## Fourth variation on the upper common boxes

**Verified local exclusion rule.** Here d is the physical ratio,
S is the atom probability, q=1-S and 0<h,k<1. For a scalar signal x
put j=t/x and U=(t-b)/t. From the common loss of sparse-corner-exclusions.md
its bias equation and negative fixed-t signal derivative are

    L=q j² U³/3,
    1/x = [1+j(2(1-U)/q-1+S U²)+L]/(1-L),
    -f_x = 2(1-x)/3 - xj(1-U-q/2) - q(2+x)j³U⁴/12.

Take (j,U)=(d,h) for x=a and (1/d,dk) for x=c. In the two cases
j²U³ is d²h³ or dk³, hence 1-L>0. Intersect the strong reciprocal
with d² times the weak one to enclose 1/a. With P=-f_s,x and
R=-d² f_w,x the strictly positive signal theorem and stationarity
give W=P/(P+R). The replay verifies these scalar identities against
the original moment and uses the alternative inverse scale T=1/t
of common-low-fourth-order.md to enclose a. All intersections retain
the exact candidate. Use the physical tests of sparse-corner-exclusions.md
with the resulting box in q,d,a,W. A strict sign on the fourth
variation along the null direction suffices only if negative.

There is a stronger test when the straight variation is inconclusive.
Write F for the full objective in a,c,Z_s,Z_w with Z=b/q and
weights V=1-W,W. For an exact minimum in this open region V,W,q
are positive. Each scalar reconstruction is (1-x)²/3+q g(x,y,Z)
with y the opposite signal. The penalty is quadratic in the signals.
Let n be the full null direction used in the straight test, with
the corresponding local triple n_i in each scalar. Let

    L_i(z)=D³g_i[n_i,n_i,z],    b_i=L_i(e_Z),
    m_s=L_s(e_x)-g_s,xZ b_s/g_s,ZZ,
    m_w=L_w(e_y)-g_w,yZ b_w/g_w,ZZ.

Here b_i denotes a derivative only in this display and the test below.
The directions e_Z for each bias and the a direction corrected by
-g_s,xZ/g_s,ZZ and -g_w,yZ/g_w,ZZ in the two biases are pairwise
orthogonal for the Hessian form. Their curvatures are qVg_s,ZZ,
qWg_w,ZZ and the bias-eliminated aa pivot A. Use this test only
when all are positive.

Consider nτ+zτ²/2 as a displacement in these four coordinates.
The linear term vanishes, the second and third vanish by the
kernel and local minimality. The fourth derivative is

    D⁴F[n,n,n,n] + 6 D³F[n,n,z] + 3 D²F[z,z].

Minimize this expression over z in the span of the three directions.
After division by q the result is

    Σ weight_i D⁴g_i[n_i,n_i,n_i,n_i]
      - 3 [ V b_s²/g_s,ZZ + W b_w²/g_w,ZZ
            + q (V m_s+W m_w)²/A ].

A strictly negative upper bound contradicts minimality by an actual
two-sided path. Nullity one is not needed for the implication. The
search takes one third of each velocity derivative of the cubic
polynomial. The independent check expands every Laurent monomial in
physical signals by generalized binomial coefficients, applies the two
velocity slots and the specified third slot directly and rejects
reversed coefficients. The two implementations share the interval
evaluation and Schur rules. Arb balls containing zero never certify
a strict sign. At the original split face and all subsequent splits
both closed children are included.

## Verified upper join at 27/32

Run hybrid_common.py 27 28 high h27 40000 48. The 14 parents gave
12,800 leaves, including 1,432 using a direct negative fourth derivative.
Recompute audit_hybrid_common.replay("h27",save=False) and compare the
result with validated-h27.json. The changed inverse scale enclosure
in the replay led to further subdivision, including 7,406 strict fourth
tests. The union check is check_common_completion.py flanks h2124 h27.
See hybrid-join-flanks.json and logs hybrid-h27, verified-h27 and
hybrid-join-flanks. At this checkpoint only 65 parent paths between
S=3/4 and S=27/32 require further verification.

## Verified lower join at 25/32

Run hybrid_common.py 24 25 high h24 40000 48. There were 29,612 nodes
over 24 parents. The 14,330 initial exclusions were independently
replayed by audit_common_stream.replay("h24",save=False). The residual
488 paths were passed to audit_reduced_common.run(["h24"]). Its
3,356 tests yielded 1,922 strictly negative reduced fourth variations.
Every unresolved parent is bisected into both closed children until
the strict bound holds. The run fails if any path remains unresolved.
The residual list digest in reduced-common-h24.json binds this check
to the input tree.

Run check_common_completion.py last-strip h2124 h24 h27. See
hybrid-join-last-strip.json and logs hybrid-h24, verified-h24,
reduced-final-h24 and hybrid-join-last-strip. The 41 parents left
at this stage have S indices 25 and 26 and d indices at least 28.

## Final verified join

Use hybrid_common.py 25 27 high h2527 70000 48. The search
visited 60,541 nodes over the last 41 parent boxes with no queued
work. Check audit_common_stream.replay("h2527",save=False) against
validated-h2527.json. It verified 29,974 leaves. For the 317 depth
cutoffs use audit_reduced_common.run(["h2527"]). Its 819 tests
produced 568 strictly negative reduced fourth variations. See
reduced-common-h2527.json and logs hybrid-h2527, verified-h2527
and reduced-final-h2527.

Run **check_common_completion.py complete** with assertions enabled
to recompute the final union and compare with hybrid-join-complete.json.
The log is hybrid-join-complete. This is the final entry point, including
the extra residual trees. The earlier check_common_frontier.py alone
covers only the first nine groups in the assembled proof. The earlier
partial reports are retained as historical checkpoints. The union check
uses previously computed component reports. A fresh mathematical replay
must also run the derivative checks above.

| Common v5 group | Parents | Primary leaves | Residual parents | Further leaves |
|---|---:|---:|---:|---:|
| First nine groups | 1105 | 111345 | 0 | 0 |
| h2124 | 94 | 8942 | 0 | 0 |
| h24 | 24 | 14330 | 488 | 1922 |
| h2527 | 41 | 29974 | 317 | 568 |
| h27 | 14 | 12800 | 0 | 0 |
| Total | 1278 | 177391 | 805 | 2490 |

The 805 residual parents were never counted as exclusions in the
primary column. The last two refinements have exactly 2L−N tested
nodes for L terminal leaves over N parents. Source and input hashes
tie their ordered paths to the previous partition. Replays may
subdivide further, which accounts for larger totals in audit counters.

Both final lists are empty. Every strict candidate is either excluded
by an earlier result or belongs to a checked tree. At a singular
minimum the required stationarity, comparisons with both axes, Hessian
conditions and one-dimensional Taylor conditions must all hold, including
at a tie. Every terminal test contradicts at least one such requirement.
The sign symmetry and ordering change coordinates invertibly on nonzero
weights. Thus both original feature labelings and both sign lifts are
covered. No step assumes a unique minimizer or a generic choice of
importance. This closes strict-interior occurrence for positive penalty.

## Independent coverage cross-check

Run audit_strict_join_intervals.py to compare with
strict-interval-sweep-v1.json. The checker sorts integer endpoints
on a depth-64 grid, independently of the prefix mass test. It
requires the right end of each interval to equal the next left end
and checks both outer endpoints. It checks each of the 1,278 common
parents, verifies the residual list digests, rechecks all five middle
mixed trees and requires each of the 104 unit tiles in the scaled
(q,d) rectangle exactly once. Missing, duplicate and overlapping
intervals are rejected. This checks the assembly and assumes the
component inequalities. See the strict-interval-sweep log.

The searches used solver/run_instrumented.py with a two-second
sampling interval. Each named log directory under experiments/output
contains events.jsonl, stats.jsonl, stdout.jsonl, stderr.log and
completion.json. The logs are local operational records. The export
manifest lists the proof trees, verification programs and certificates.
The failed and budget-limited exploratory trials are not needed to
establish the theorem.
