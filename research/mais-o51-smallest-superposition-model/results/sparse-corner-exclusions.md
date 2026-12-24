# Sparse corners and the common diagonal

**Verified by analytic bounds and interval replay.** For unequal nonzero
magnitudes at a global minimum with positive importances and penalty,
exclude singular Hessians in the following strict chambers.

* Common/common for 0 < q = 1-S ≤ 1/16 and either 0 < d ≤ 1/16
  or 31/32 ≤ d < 1.
* Mixed-weak for 0 < q ≤ 1/32 and 0 < d ≤ 1/32.

The upper partition in intermediate-singularity-bands.md fills the gap
between the two common intervals for this q range. These arguments do
not treat the activation seam. All derivatives are within open chambers.

## Bounds used at the root

Use sparse-singular-limit.md for the two equivalent scalar formulas f,
with division by q already made. Order squared signals a>c>0, let
t=√(ac), d=t/a, and divide by the strong importance. The reconstruction
is f_s+w f_w, w>0, and the penalty is 2Lac. Bias stationarity gives
a≤1/S and 0<b_i≤q/(2S²). The axis bound is min(1,w)(1/3-q/4).
For x≤1 each scalar costs at least (1-x)²(1/3-q/4).
Thus a≥1-1/√2>29/100 and when c<1,

    w ≤ 1/(1-c)²,    (1-a)_+² ≤ 2wc.

In the two small-d boxes c≤1/240 and c≤1/992 respectively. Hence
w≤101/100 and a≥9/10 and 19/20 respectively. For a target input
at least 1/2 the strong prediction is active for every interference
input because d<1/2. Variance on continuous interference gives
f_s≥qt²/24. The weak axis comparison gives f_s≤2wc/3, so w≥qa/16.

Put r=q/t. The stationary ratio lemma of ordinary-interior-comparison.md
gives r<8/((4-d)a) in common and r<2/((1+d)a) in mixed.
By the scalar half-gradient argument in milestone-4-sparse-tail-curve.md,

    S b_s ≤ (1-a)q/2+q²t.

For a<1, the strong signal derivative divided by two is at most
-S(1-a)/3+b_s/2 and the weak one at least -1/3, at fixed t.
Ratio stationarity equates the former to w d² times the latter.
Consequently S(1-a)≤3b_s/2+w d².

## Common near the axis

Here b_w>t(1-d) gives r>2S²(1-d)>8/5. Also r≤23/10, t≤1/15,
K=(t-b_w)/t² lies in (0,1/a), and

    H=b_s/t² ≤ (r/S)(√(2w/a)/2+q) < 21/10.

Use coordinates (a,t,b_s,b_w) with c=t²/a. The penalty depends on t
alone. The replay checks the transverse block in (a,b_s,b_w) is
positive definite by checking both t-scaled bias curvatures and the
remaining Schur pivot. Any null direction can therefore be scaled to
(tA,1,t²U,tV). Solve the three transverse rows for A,U,V. These are
frozen velocities in the directional derivative. For each scalar the
five stored Hessian fields are f_aa, f_ab, t f_bb, f_at/t and f_bt/t
(strong) or f_bt (weak). With X=D³f_s/t and Y=t D³f_w, the weak
expression has one pole, -2a²Kr/t. Evaluate the regular remainder
by interval Horner and bound the subtracted positive quantity below
using the upper endpoint of t and the nonnegative lower bound on K.
The checks prove Y<0 and tX+max(inf w/sup t,inf(ra/16))Y<0.
This bounds the full cubic above, contradicting two-sided minimality.

Run audit_common_corner_profile.run(16) with assertions enabled. It
checks the affine and direct moment expressions agree symbolically,
rejects a reversed cubic and covers the six-dimensional box recorded
in common-corner-16-v1.json. Its 512 initial cells required 2,076
tests at 224 bits with no unresolved cells. See common-corner-audit16.

## Mixed near the axis

Use H=b_s/(qt²), K=b_w/q and X=(a-1)/t². The weak bias inequality
q(1-c)/2≤b_w and the bounds above imply 49/100≤K≤54/100.
Here r≤13/6 and t≤1/31. Combining the strong inequalities gives

    H ≤ [w/(2Sa²)+r]/[S-3q/(4S)] < 4,
    -2 < -(3qH/2+w/a²)/S ≤ X ≤ 2r < 5.

For a≥1 the same upper estimate for H follows from H≤r/S.
Use r=tℓ when q≤t², t=rℓ otherwise, so 0<ℓ≤1. Work in (a,c,b_s,b_w).
With c=t²/a in a scalar expression, physical partial derivatives are
∂a+t∂t/(2a) and a∂t/(2t). Set m=q except for the weak term on
the second chart where m=r. The stored entries are

    aa=f_aa, ac=f_ac-f_c/a, ab=m f_ab, ba=q f_ab/m,
    bc=q f_bc/m, bb=q f_bb, cc=f_cc.

The last entry includes a factor ℓ² on the second chart. The correction
in ac incorporates the penalty by c stationarity after summation.
The bias test intersects K with a scalar interval Newton step (slope
bb). The ratio equation Σ(f_a-d²f_c)/t²=0 is affine in X after
replacing a-1 in pole terms by t²X. Here Σ uses weights 1,w.
Intersect with a=1+t²X and retain only possible stationary points.

For a positive transverse pivot Σ(aa-ab ba/bb) and positive bb,
a null vector must have velocities (u,1,m_s B_s,m_w B_w), where

    u=-Σ(ac-ab bc/bb)/Σ(aa-ab ba/bb),  B_i=-(bc_i+ba_i u)/bb_i.

Test the remaining c row, multiplying by ℓ² on the second chart.
The bias terms in that row are m_i² bc_i B_i/q before this scaling.
For n=3,4 multiply the straight directional derivative by t^(2n-3)/q.
The penalty drops out. On the second chart compute ℓ²M+wN where M is
the strong scaled derivative and N includes the additional ℓ² on the
weak derivative. For N>0 the bound ℓ²/w≤16ℓ/(r²a) also suffices
when N+min(M,0)16ℓ/(r²a)>0. A nonzero cubic or a strictly negative
fourth derivative excludes a minimum.

Search with mixed_corner_search.py 0 30 30000 0e and the analogous
1 30 30000 1e. The replay verify_mixed_corner.run() checks the
identities by monomial expansion a^i t^j b^k=a^(i+j/2)c^(j/2)b^k,
undoes the pole replacements and rechecks every interval using the
alternative moment formula. It shares the cut rules with the search.
The 256-bit replay rejected a missing leaf and reversed derivatives
and closed 158 and 171 leaves. See mixed-corner-32-v1.json and logs
mixed-corner-0e, mixed-corner-1e and verify-mixed-32a.

## Common near equal magnitudes

Write Z=b/q and g=(f-(1-x)²/3)/q, with x the own signal and y the
other. The Laurent expression at t=√(xy) is regular in q at zero.
Use W=w/(1+w), weights 1-W,W and scaled bias intervals
[0,1/(2S²)]. Contract each using g_Z=0 and positive g_ZZ on the
interval. Test the chamber, both axes and the ratio equation
F_a=d²F_c for the weighted reconstruction F. When the coefficient
of W is separated from zero, intersect W with its linear solution.

Eliminate Z using each scalar's Schur correction
-q g_iZ g_jZ/g_ZZ. Subtract F_c/a from the weighted cross entry
using c stationarity. Test the resulting 2 by 2 matrix for positive
semidefiniteness and singularity. A positive diagonal pivot fixes
one velocity to one and determines the other. For velocities U,V in
own and other signals the bias velocity is -(g_xZ U+g_yZ V)/g_ZZ.
Along this straight line in (a,c,Z_s,Z_w) the cubic and quartic of
the full loss divided by q equal the corresponding weighted derivatives
of g. No higher bias derivatives enter this necessary test.

The search physical_diagonal.py diag-a 0 36 40000 covers the closed
box [0,1/16] × [31/32,1] × [29/100,16/15] × [0,1] in q,d,a,W.
The endpoint q=0 is used only for bounds. Run verify_physical_diagonal.run()
for an independent binomial expansion with shared interval cuts.
All 2,444 leaves passed at 256 bits, including 601 negative fourth
derivatives. Missing-leaf and reversed-derivative controls failed as
required. See common-diagonal-16-v1.json and the physical-diag-a and
physical-diag-review logs. All log names refer to experiments/output.

## Verified extensions to d ≤ 1/8 and the mixed diagonal

These extend the initial boxes above. The axis, variance, stationarity,
Schur and Taylor arguments are unchanged. The new numerical bounds
below are rational and checked by the replays.

**Mixed-weak.** Take q≤5/32 and d≤1/8. Then S≥27/32, c≤1/54,
w≤26/25 and a≥4/5. The same inequalities give t≤4/27, r≤5/2,
0≤H≤5, -4≤X≤5 and 49/100≤K≤71/100. Impose t≤a/8 and
r(a+t)≤2. Divide the strong bias equation by t² after replacing
(a-1)/t² by X. Its derivative in H is exactly q f_bb. Thus interval
Newton in H is regular even on boxes touching t=0. The actual
identities concern t>0. The chart split and all other derivative
scalings remain those of the smaller mixed box.

Use mixed_normalized_axis.py with arguments 0 44 60000 norm0 and
1 44 60000 norm1. The replays verify_normalized_axis.audit(0,"norm0")
and audit(1,"norm1") proved all 4,289 and 4,363 leaves at 256 bits.
See the two mixed-normalized certificates and logs normalized-axis-0,
normalized-axis-1, normalized-axis-check0 and normalized-axis-check1.
Earlier ext0 and ext1 searches gave partial results only. A Windows
checkpoint replacement failed in ext0 and ext1 reached its node limit.
Neither contributes to the claim.

**Common/common.** The stationary ratio bound forces q<8/31 for
d≤1/8. Set S₀=23/31, c₀=1/(64S₀). Then a≤31/23,
w≤(1-c₀)^(-2)<21/20, and 2c₀/(1-c₀)²<(21/100)² implies
a≥79/100. The same inequalities give t≤31/184, 19/20≤r≤27/10,
H=b_s/t²≤4 and K≤100/79. Use the common coordinate conventions.
At fixed t and biases put Z=(a-1)/t². Ratio stationarity gives

    Z = -3/2 [(f_s,a - 2(a-1)/3)/t² + w f_w,a/t²].

Intersect a with 1+t²Z. Contract r by the weak bias equation
r f_w,b=0, then H by (f_s,b-(a-1))/t+tZ=0. In each Newton step
all other entries including Z are treated as fixed unknowns in
their current intervals. The same transverse cubic check applies.
The inequalities t≤a/8, aK≤1, w≥tra/16 and r(4a-t)≤8 are necessary.

Run common_extended_axis.py then resume_common_corner.py. The complete
tree common-extended-b.json combines 60,000 original and 26,931 new
nodes. The replay verify_common_extended.run() checks the alternate
affine formula for the five Hessian fields, cubic, normalized gradients
and Newton derivatives. It verified all 43,466 leaves at 256 bits.
See common-extended-v1.json and logs common-extended-a, common-extended-b
and review-common-extended.

**Mixed diagonal.** For 0<q≤5/32 and 15/16≤d<1 use the preceding
physical diagonal argument with the mixed formula for the weak
feature. The only chamber change is the inequality b_w≤t-c.
Run mixed_sparse_panel.py mp30b 30 32 5 56 80000. The independent
binomial replay review_sparse_panels.check("mp30b",30,32,5) verified
all 21,148 leaves at 256 bits. See sparse-panel-mp30b-v1.json and
logs mixed-panel-30b and review-mp30b. Each of these extensions
includes missing-path and reversed-derivative controls.

## Contracted physical panels

**Verified.** Apply the physical diagonal test above on the following
boxes in (q,d). The other coordinates are a in [29/100,1/(1-sup q)]
and W in [0,1]. The arithmetic encloses the full closed boxes for
tests on the indicated strict chambers.

| Proof | Weak chamber | q | d | Leaves |
|---|---|---|---|---:|
| m4a | mixed | [0,1/32] | [1/8,15/16] | 22512 |
| c29a | common | [0,1/8] | [29/32,1] | 26002 |

For F the weighted reconstruction write its two partials as
α(a-1)+P and β(c-1)+R where α=2(1-W)/3 and β=2W/3.
Write the penalty as λac in this normalization, λ>0. If the two
diagonal entries A,C of the bias Schur complement are positive,
the full off-diagonal entry must be ±√(AC). Intersect with the
known sign whenever determined. If the negative root lies strictly
below the reconstruction cross entry it is impossible since λ>0.
Subtract the reconstruction cross entry to enclose λ. At a stationary
point intersect a with both

    (α-P)/(α+λd²),   (β-R)/(βd²+λ).

Use only denominators bounded away from zero. The full objective
F+λa²d² must still satisfy both axis comparisons. If the enclosure
of a shrinks sufficiently, repeat the original tests on this
smaller box. The update follows from necessary equations and loses
no candidate. Evaluate rational expressions as Laurent polynomials
in own signal and interference ratio with positive denominators.

From experiments run contract_physical.py m4a 1 4 30 1 140000
and contract_physical.py c29a 0 29 32 4 100000. The independent
monomial replay audit_physical_contraction.review with each name
checks all derivatives and the binary partition, then repeats the
shared interval rules at 256 bits. It rejects reversed high derivatives
and a missing path. See contract-m4a-v1.json, contract-c29a-v1.json
and logs contract-m4a, contract-c29a, audit-contract-m4a and
audit-contract-c29a. The broader uncontracted mp430 and cp2932
trials are not dependencies.
