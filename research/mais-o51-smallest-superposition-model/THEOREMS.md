# Theorem register

## 2026-12-23 — Strict-interior singularity excluded

**Verified computationally.** For 0<S<1, I>0 and λ>0, every non-axis
global winner in strict common/common or strict mixed-weak has positive
definite physical Hessian. The [unequal-magnitude proof](results/intermediate-singularity-bands.md)
and [equal-magnitude exclusion](results/symmetric-singularity-exclusion.md)
cover both orders and all ties. See the [final certificate](certificates/hybrid-join-complete.json).
The [affine-weak theorem](results/affine-singularity-exclusion-complete.md)
also includes its activation seam. The [singular interface example](results/singular-interface-winner.md)
and [finiteness theorem](results/finite-minimizing-fibers.md) are compatible
with this result. No classification of the entire singular interface
locus is asserted here.

## 2026-12-21 — Finite fibers and singular winners

Every admissible triple has finitely many global minimizing configurations,
at most 9184 by a coarse algebraic bound. See
[finite minimizing fibers](results/finite-minimizing-fibers.md).
An [isolated singular global winner](results/singular-interface-winner.md)
exists at the mixed/common interface. [Strict interior tests](results/strict-interior-singularity-tests.md)
exhibit singular local minima that lose globally. The strict-interior
occurrence question was closed by the 2026-12-23 result above.

## Superseding status - 2026-12-07

**Milestone 6 complete under the revised exact-algorithmic criterion.**
See [the assembled theorem](results/final-classification-theorem.md) and
[status reconciliation](results/milestone-6-completion-reconciliation.md).
The completeness audit and established-case reconciliation are closed at
their stated scopes. Rational/algebraic inputs have a finite exact procedure;
arbitrary real inputs have a semialgebraic characterization.

Milestones 7-8 remain open for final independent dependency/export replay,
adversarial audit, the deferred unrestricted anchor benchmark and publication
assembly. Practical unrestricted non-axis ray execution is not claimed.
Earlier status entries below are historical and superseded where they describe
these completed Milestone 6 obligations as open. Evidence and failures remain
preserved. Existence does not require global coercivity in all bias directions.


**Milestone 6 progress (verified, exact whole-ray certificate).** At S=3/5,
I=9/10 every 0<lambda<lambda_c has exactly one sign orbit (two configurations),
with original feature 1 larger and both chambers ++-+. There is no internal
tie, chamber change, or exchange. Counts below/at/above disappearance are
2/4/2. The result transfers to I=10/9 and persists on an unquantified open
parameter neighborhood. The replay passed 27 panels and 2,065 exclusion leaves,
plus false-claim controls. [Proof and exact recovery](results/milestone-6-unequal-three-fifths-ray.md).
The full normalized phase-region classification and unrestricted selector
comparison remain open; [current scope](results/milestone-6-phase-atlas-status.md).


**Milestone 5 (verified finite root-selection theorem).** For every admissible sparsity and importance the finite real-root selection rule gives the exact disappearance threshold, its finite maximizers, and its attainment type. At (3/5,9/10) the threshold is in [26911928841284326099348,26911928841284326099349] times 10^-24, with exactly four minimizers at equality. [Proof, scope and replay](results/milestone-5-finite-threshold.md).

**Milestone 5 progress (verified).** For every positive importance and penalty all non-axis global winners have opposite signs and positive biases. For 0<I<=1 there is a positive critical importance below which all positive penalties select axes. At small q=1-S the cutoff is (2+sqrt(2))*q/8+(11/32+sqrt(2)/8)*q^2+O(q^3). For fixed k>(2+sqrt(2))/8 and I=kq there is a unique non-axis threshold orbit for sufficiently small q. [Proof and replay](results/milestone-5-unequal-participation.md).

**Milestone 4 complete (verified, computer-assisted).** Every positive-penalty ray at equal feature importance is classified for 0<S<1, including all interior symmetry exchanges, disappearance ties and multiplicities. [Complete phase table](results/milestone-4-complete.md) and [final proof and replay](results/milestone-4-sparse-tail-curve.md). Earlier status entries below record the coverage at the time they were written.

**Verified.** For all sufficiently small positive q=1-S, the entire equal-importance regularization ray has counts 2,6,4,8,4, with one symmetry exchange T=q/3-25q^2/24+141q^3/64+O(q^4). At threshold lambda_c=q/3-3q^2/4-6^(1/3)q^(7/3)/16+O(q^(8/3)). See results/milestone-4-sparse-full-rays.md.

**Verified.** The equal-importance ray is fully classified for every 0<S<=4/5. S1 is in (0.26639,0.26641), S2 in (0.29359,0.29361), and Sstar in (0.34410,0.34414). In the sparse limit, the first penalty admitting an asymmetric winner is q/3-25q^2/24+o(q^2); disappearance is q/3-3q^2/4-6^(1/3)q^(7/3)/16+O(q^(8/3)), with a unique asymmetric orbit at the non-axis tie for sufficiently small q. The full asymmetric interval from any fixed second-order coefficient in (-25/24,-3/4) up to disappearance has unique orbit for sufficiently small q. Evidence: results/milestone-4-low-ray-exchange.md, results/milestone-4-intermediate-rays.md, results/milestone-4-upper-rays.md, results/milestone-4-sparse-boundary-layer.md, results/milestone-4-sparse-interior-layer.md.

**Verified.** For I=1 and 0<S<=1/4 the counts below, at and above disappearance are (4,8,4) for S<S0 and (4,4,4) otherwise. All subthreshold winners form one asymmetric orbit. On [Sx,SB] they form one symmetric orbit. All non-axis global winners have opposite signs. Just above SB there is a unique local symmetric/asymmetric exchange and the asymmetric penalty interval opens linearly. See results/milestone-4-dense-rays.md, results/milestone-4-central-rays.md, results/milestone-4-sign-exclusion.md, results/milestone-4-sparse-exchange.md.

**Verified Milestone 4 results.** At I=1 the non-axis threshold winner on [Sx,SB) is the unique symmetric orbit. At SB in (0.76338,0.76339) it ties one asymmetric orbit and the axes (ten configurations). Above SB all threshold non-axis winners are asymmetric. At 3/5 the full open subthreshold ray is symmetric. At any S the competitive symmetric family has one analytic branch. As S tends to one the threshold interference tends to zero. See results/milestone-4-sparse-exchange.md, results/milestone-4-symmetric-family.md and results/milestone-4-three-fifths-ray.md.

**Milestone 4 (verified).** For I=1 disappearance is continuous exactly on [S0,Sx), and is a jump on (0,S0) and [Sx,1). At S0 the interference has a square-root law. For each epsilon in (0,1/3), sufficiently small q=1-S has exactly two symmetric opposite-sign minimizers for every 0<lambda<=(1/3-epsilon)q. See results/milestone-4-intermediate-disappearance.md and results/milestone-4-sparse-interior.md.

**Verified global boundary (Milestone 4).** For I=1 and 1/2<=S<=5017/10000, the exact global disappearance threshold is max(u(S),M(S)), with a unique crossing Sx in (0.5016569324,0.5016569329). At disappearance there are four axes below Sx, and four axes plus two symmetric non-axis configurations at and above Sx in this strip. The local diagram at the crossing has a unique symmetric/asymmetric exchange on the lower-S side with a cubic separation from M. See results/milestone-4-global-crossing.md. The full varying-sparsity diagram remains open. For I=1 and 0.79<=S<1 all non-axis threshold minimizers have unequal magnitudes. At least four asymmetric configurations coexist with the four axes.

**Milestone 4 (verified partial classification).** Equal importance: all non-axis winners have unequal magnitudes for 0<S<=1/4 at every positive regularization. Below the cubic-zero sparsity, asymmetric configurations coexist with the axes at disappearance. The restricted symmetric/local crossing Sx is unique on [0.5,0.5017], in (0.5016569324,0.5016569329); jump disappearance holds on [Sx,1). See results/milestone-4-dense-and-crossing.md.

**Milestone 4 (verified).** For I=1 and every 5017/10000 <= S < 1, a non-axis global minimizer coexists with the axes at disappearance. At fixed S, non-axis optimizers stay bounded away from zero interference as the threshold is approached from below. At least one change of threshold behavior lies strictly between 1/2 and 5017/10000. See results/milestone-4-explicit-coexistence-band.md.

Milestone 4 progress (verified): the full half-slice phase sequence persists for S in an open interval about 1/2. Its two analytic boundaries both increase locally, and the intervening asymmetric phase narrows. Global axis/symmetric coexistence persists on the disappearance curve near S=3/5. The set of sparsities with threshold coexistence has at least one boundary point strictly between 1/2 and 3/5. The interval radii and the full equal-importance diagram remain open. See results/milestone-4-local-phase-boundaries.md.


Milestone 3 (verified, computer-assisted). For S=1/2 and I=1 the global minimizer counts on (0,T), {T}, (T,u), and [u,infinity) are respectively 2, 6, 4, and 4. T is the unique symmetric/asymmetric loss crossing isolated in certificates/half-continuum-cross.json, approximately 0.0232982551. The disappearance threshold is exactly u=5*sqrt(10)/48-235/768 with continuous approach from the asymmetric side. The endpoint proof and the continuum checks replace the legacy fixed-point anchors. See results/milestone-3-complete-half-slice.md and experiments/replay_half_slice.py. The varying-S and unequal-importance diagrams remain open.


2026-11-30. Milestone 2 is complete for the five stored fixed-parameter global certificates. All five passed isolated replays. The newly closed unequal-importance case has exactly two global configurations (49,058 leaves). The exact coexistence case has four axis and two non-axis global configurations attaining 7/75 (51,313 leaves). See GLOBAL_CERTIFICATES.md for commands and scope. The full regularization slice and parameter-space classification remain open. This record supersedes older status entries below.


**2026-11-30, asymmetric fifth global result independently verified.** At (S,I,lambda)=(1/5,1,1/200), exactly four global configurations are obtained from the unique oriented root specified in certificates/asymmetric-fifth-root-box.json by simultaneous weight reversal and feature swap. The NEW full-domain replay in certificates/asymmetric-fifth-global-replay.json has 28,493 leaves and no unresolved region; the standalone bundle also passes isolated replay. Proof: results/asymmetric-fifth-independent-proof.md. This reinstates this fixed-triple claim only; it makes no novelty or full phase-diagram claim.

**2026-11-30, exact stationary tie (verified at this scope).** At S=3/5,I=1, the algebraic regularization and point in certificates/exact-tie-three-fifths.json have loss exactly 7/75 and zero full gradient, with strict chamber feasibility. Independent replay: experiments/check_exact_tie.py; proof: results/milestone-2-audit.md. This verifies the equality and stationary candidate, not global coexistence, local minimality, or novelty. The legacy component sampler's general completeness claim is disproved by the synthetic vertical-curve witness in experiments/test_singular_replay.py; no MAIS theorem is disproved by that synthetic example. General T33-T36 certification remains under audit.

**T42 — Milestone 1 completed, 2026-11-29 (EXACT_COMPUTATIONAL_CERTIFICATE).** At (S,I,lambda)=(1/2,1,1/100), the only global minimizers are (+sqrt(r),-sqrt(r),B(r),B(r)) and their simultaneous weight sign reversal, with r and B defined by the exact symmetric certificate. The independent full-domain replay has zero unresolved leaves; see results/milestone-1-independent-proof.md and certificates/target-milestone1-replay.json. Dependencies: existence, T23–T24, corrected positive-bias sublevel structure, T30, T40–T41, exact root/gradient and interval convexity checks. This supersedes the earlier unverified status of the TARGET triple only; other T33–T36 global claims remain under audit.

T41 (2026-11-29): EXACT_COMPUTATIONAL_CERTIFICATE — independent closed-box coverage at the target (1/2,1,1/100), with 184 loss exclusions, 109 orientation exclusions, and 1933 explicitly unresolved leaves. Every global minimizer satisfies 6229/25600 <= |w1*w2| <= 11621/6400 and 281/1024 <= max(w1^2,w2^2) <= 38359/12800. See results/target-scalar-cover.md. This is a certified necessary region, not a global winner certificate.

2026-11-29 addition: T40, ANALYTICALLY_PROVED — at (S,I,lambda)=(1/2,1,1/100), every global minimizer has 13/200 < |w1*w2| < 107/50, for either weight sign. See results/target-search-window.md and experiments/verify_target_search_window.py. The global replay checker now returns UNRESOLVED for legacy reports without coverage evidence; its exact T11 axis route remains available.

Audit notice (2026-11-28): see `results/publication-audit-2026-11-28.md` before relying on the status labels below. The independent global replay checker accepts a demonstrably false axis-only claim; T32–T36 are not independently globally verified by that replay. T38's ordinary second-derivative assertion fails at b=0 and needs one-sided curvature wording; its printed ---+ SOS identity omits q. Historical entries are retained for provenance. These findings do not disprove the proposed global phase sequence.

Updated 2026-11-28. This register supersedes broad completion claims in historical drafts. Status labels follow MASTER_DIRECTIVE.md. ANALYTICALLY_PROVED denotes a written argument; it does not imply independent external review. Legacy exact checks were rerun in the preceding review unless a new run is explicitly recorded in VERIFICATION.md. The whole global classification remains UNRESOLVED.

Common domain: 0<S<1, q=1-S, mu=q/2, v=q/3-q^2/4, I>0, lambda>0. F, a,c,z,t have their existing definitions. References below supply full formulas and detailed hypotheses.

| ID | Precise result / source | Dependencies | Scope and boundaries | Status / independent check |
|---|---|---|---|---|
| T01 | E[X]=q/2, E[X^2]=q/3, Var(X)=v | Distribution | Global | ANALYTICALLY_PROVED; algebraic Lean components |
| T02 | Simultaneous weight sign flip; L(I,lambda)=I L(1/I,lambda/I) after feature swap | Objective | Global, axes included | ANALYTICALLY_PROVED |
| T03 | J=F(a,z,b1)+I F(c,z,b2)+2lambda ac, z^2=ac; biases decouple | Independence | Global | ANALYTICALLY_PROVED; exact integration cross-check |
| T04 | Positive-lambda global minimum is attained | T01,T03,T06 | Global, compact representatives; no lambda=0 assertion | ANALYTICALLY_PROVED; prior cold read, algebraic bound in Lean |
| T05 | Axis optimum min(1,I)v; unique favored-axis family, both families at I=1 | T01,T03 | Global axis locus | ANALYTICALLY_PROVED; exact witnesses |
| T06 | Scalar H_alpha has unique minimum f(alpha) at s0; exact two-case formulas | Distribution | alpha>0, includes alpha=1; alpha=0 handled separately | ANALYTICALLY_PROVED; exact symbolic check |
| T07 | F(alpha,z,b)>=f(alpha)>=v(1-alpha)_+^2; first strict for alpha>0,z!=0 | T06 | Global, either sign | ANALYTICALLY_PROVED |
| T08 | Conditional scalar residual h has one nondead sign change | Scalar integration | All shifts, includes interfaces | ANALYTICALLY_PROVED; independent factored formula |
| T09 | At every nondead bias stationary point, interference-amplitude derivative is positive for either sign | T08 | All alpha>0,t>0; interfaces included | ANALYTICALLY_PROVED; opposite-sign theorem closes M-ppmp |
| T10 | Opposite bias s0<b<s0+t; positive bias s0-t<b<s0; global nonaxis signal derivatives negative | T09 | Stationary nondead biases / global nonaxis points | ANALYTICALLY_PROVED |
| T11 | Only axis minimizers for lambda>=min(1,I)v; hence finite lambda_c upper bound | T05,T07 | Global, equality included | ANALYTICALLY_PROVED; exact square identity |
| T12 | Explicit threshold lower bound from weights (1,-sqrt(d)), zero biases, 0<d<=1 | Feasible witness | I<=1, positive bound only | ANALYTICALLY_PROVED; exact expression checked |
| T13 | lambda_c/q -> min(1,I)/3 and lambda_c/(min(1,I)v)->1 | T11,T12 | Fixed I>0, S->1- | ANALYTICALLY_PROVED |
| T14 | Corrected Peano identity; sign dominance for b+t*mu>=-alpha^2/(alpha+1), strict iff b<t*S in that region | T08 | Stated midpoint domain; does not cover L5c-rem | ANALYTICALLY_PROVED; kernel independently checked |
| T15 | Fully-active same-sign and dead-X bounds; listed chamber polynomial derivative inequalities | Existing local lemmas | ONLY hypotheses of each declaration; no full three-phase restriction asserted | LEAN_VERIFIED algebraic components; correspondence previously reviewed |
| T16 | Exact chamber formulas, matching values and first derivatives | Direct integration | Both signs, all closed chambers | ANALYTICALLY_PROVED; independent moment identity now checked |
| T17 | Corrected theta and kappa uniquely minimize local S-I quadratic coefficient; C_true formula | T16 | Fixed parameters, specified local chamber only | ANALYTICALLY_PROVED; exact symbolic check |
| T18 | c3=2I v kappa_star-q^2(1-theta_star)^4/6, explicit I_cubic(S) | T17 | Local coefficient, not global transition | ANALYTICALLY_PROVED; exact symbolic check |
| T19 | I=1 cubic-zero polynomial has unique admissible root; reduced quartic positive there | T17,T18 | Local only | EXACT_COMPUTATIONAL_CERTIFICATE; rational interval and branch checks |
| T20 | Seven rational configurations strictly beat axis at the recorded triples | Direct exact integration | Specified points; two use lambda=0 baseline | EXACT_WITNESS; independently rerun previously |
| T21 | 72 polynomial systems cover every nonaxis global minimizer, including interfaces | T04,T16 | Global candidate reduction | ANALYTICALLY_PROVED; generator rerun 2026-11-28 |
| T22 | Feasible critical loss values finite; min J is min(axis,critical values) | T21, semialgebraic Sard | Fixed admissible triple; continuous critical sets retained | ANALYTICALLY_PROVED; NOT executable full root selection yet |
| T23 | Explicit U_a,U_c,T and bias box contain all global minimizers | T05,T07,T10 | Global, normalized I<=1, axes included | ANALYTICALLY_PROVED; formulas checked; see B1 |
| T24 | For every alpha,t>0, opposite-sign bias has exactly one global minimizer and one nondead stationary point | T08,T10 | Global in bias, interfaces included | ANALYTICALLY_PROVED; explicit derivative proof plus independent sample root enumeration; see B2 |
| T25 | F=q/3+M-partial_a M | Differentiation under expectation | Nonzero rational formula; axis limits stated separately | ANALYTICALLY_PROVED; all-chamber symbolic identity; see B3 |
| T26 | Stationary aD1=IcD2; I=aD1/(cD2); lambda=-(2aD1+t(E1+IE2))/(4t^2) | T10, chain rule | Nonaxis, negative signal derivatives justify division | ANALYTICALLY_PROVED; symbolic chain-rule check; see B4 |
| T27 | V nondecreasing, concave; all optimizer selections have nonincreasing interference; no axis reappearance | T04,T05 | lambda>0, coexistence included | ANALYTICALLY_PROVED; two-optimality-inequality proof |
| T28 | Threshold quotient identity; positive-threshold coexistence iff supremum attained; nonattainment forces t->0 along optimizers | T23,T27,T11 | lambda_c=0 treated separately | ANALYTICALLY_PROVED; compactness argument |
| T29 | Exact rational-input bias candidate enumeration and comparison, or explicit UNRESOLVED | T10,T16 | Both signs, interfaces; not algebraic inputs or flat components yet | EXACT_COMPUTATIONAL_CERTIFICATE on five recorded tests; completeness of successful procedure proved |
| T30 | Unique squared weight r and bias in equal-magnitude opposite-sign family at (1/2,1,1/100) | T24,T16, resultants | Restricted family only; both sign-flip configurations | EXACT_COMPUTATIONAL_CERTIFICATE, symmetric-half-1-001.json; separate moment-formula replay passed |
| T31 | Truncated-power formula M(a,z,b) and F_S = q/3 + M - d_a M match all 12 chambers, derivatives, interfaces, and z->0+-, a->0+, (a,z)->(0,0) limits | Direct integration, T16 | All a>0, z!=0 and explicit axis limits | EXACT_COMPUTATIONAL_CERTIFICATE / ANALYTICALLY_PROVED; experiments/verify_task21_truncated_power.py passed all 5 suites |
| T32 | Unrestricted certified fixed-parameter global solver over all 72 systems with exact algebraic comparisons, small-t tail cutoff, Krawczyk + factored FLINT elimination | T21,T22,T23,T31 | Fixed exact rational/algebraic (S,I,lam); fails closed to UNRESOLVED | EXACT_COMPUTATIONAL_CERTIFICATE; solver/certified_global.py, solver/algebraic_core.py, algebraic/exact_elim.py, experiments/test_phase2_solver.py |
| T33 | Unrestricted global optima at (1/2,1,1/100) [NON_AXIS_OPTIMAL, 2 sym], (3/5,1,lam_sym) [AXIS_NON_AXIS_COEXISTENCE, 6 mins], (1/5,1,1/200) [NON_AXIS_OPTIMAL, 4 asym], (4/5,5,1/100) [NON_AXIS_OPTIMAL, I>1 swap] | T32,T02,T05 | Fixed test triples with all competitors eliminated | EXACT_COMPUTATIONAL_CERTIFICATE; certificates/global-*.json + independent unified_loss replay check_global_certificate.py |
| T34 | Global AXIS_ONLY_OPTIMAL at (1/2,1,1/20) and exact algebraic (1/2,1,lam_loc*); positive small-t tail cutoff (6.103515625e-05) at exact tricritical (S_tri,1,lam_loc*) | T17,T18,T19,T32 | Exact parameter points | EXACT_COMPUTATIONAL_CERTIFICATE; experiments/test_phase2_solver.py |
| T35 | Task 4.2 Fixed-interference envelope H_{1/2,1}(t) on [0.638, U_a]: uniquely symmetric S-II* on [0.638, 1.58], d(lam_sym)/dt <= -0.0101 < 0 on [0.638, 0.945], H_sym'(t) > 0 on [0.945, U_a], and E_0 > 5/48 on [1.58, U_a] | T23,T24,T31 | S=1/2, I=1, all t >= 0.638 | EXACT_COMPUTATIONAL_CERTIFICATE; phase_diagram/half_slice_solver.py (`certify_C3_large_t_envelope`) |
| T36 | Milestone 3.2 (Milestone B) Complete S=1/2, I=1, lam > 0 slice: sym S-II* unique on (0, lam_tr), 6-min coexistence at lam_tr in [0.0232982551 +/- 1.51e-11], asym S-I unique on (lam_tr, lam_loc*) with t->0, continuous disappearance into AXIS_ONLY_OPTIMAL on [lam_loc*, inf) | T11,T14,T15,T19,T27,T32,T35 | Complete open ray S=1/2, I=1, lam > 0 | EXACT_COMPUTATIONAL_CERTIFICATE; experiments/verify_half_slice.py, results/milestone-B-half-slice.md, certificates/milestone-B-half-slice.json |
| T37 | Unrestricted positive-sign bias uniqueness fails (DISPROVED): coexisting strict local minima (--++ vs -+++ at (7/10,3/5,1)), --++ global victory ((16/25,1/160,7/10)), ---+ global victory ((1/2,5,3)), and deg-6 exact algebraic double-global-min tie at (7/10, a_tie, 7/10) | T16, T29 | Unrestricted (S, a, bt) > 0, all above v(S) | ANALYTICALLY_PROVED & EXACT_COMPUTATIONAL_CERTIFICATE; experiments/certify_positive_bias_structure.py, results/positive-sign-bias-structure.md |
| T38 | Positive-sign bias classification & Sublevel Uniqueness: C^1(R), F > v(S) strictly on {a+b <= 0} by exact SOS, d3F/db3 > 0 on (-a, 0) = (-+-+ union -+++), d2F/db2 = 2 on ++++; hence at most 1 local min in {a+b<=0} and 1 in {a+b>0}, and on {F <= v(S)} (holding at every global min for all S,I,lam via T07) the minimizing bias is unique in {a+b>0} with d2F/db2 > 0 | T07, T16 | All S in (0,1), I > 0, lam > 0 | ANALYTICALLY_PROVED & EXACT_COMPUTATIONAL_CERTIFICATE; experiments/certify_positive_bias_structure.py, results/positive-sign-bias-structure.md |

B1–B4 refer to results/directive-foundations-2026-11-28.md. T27–T28 are in results/regularization-geometry.md. No new claim is marked INDEPENDENTLY_AUDITED by an external reviewer.

| T39 | If a non-axis global minimizer has w2=-w1!=0, then I=1; thus unequal importance excludes equal-magnitude antipodal global minimizers | T10,T24, fixed-t feasible variation | All 0<S<1, I>0, lambda>0; does not exclude unequal-magnitude opposite-sign weights | ANALYTICALLY_PROVED; independent chain-rule and boundary audit in results/unequal-importance-antipodal-exclusion.md |


## Independent certificate update — 2026-11-30

Verified: the near-transition triple (1/3,1,3987/1000000) has exactly four global configurations; its independently replayed cover has 47,348 leaves and no unresolved region (certificates/third-3987-global-replay.json). The new two-sign small-t exclusion at S=3/5 is proved in results/coexistence-small-interference-proof.md and replayed by check_coexistence_tail.py; it is not a global coexistence certificate. Historical claims outside these scopes remain subject to the earlier audit downgrades.


**Exact disappearance threshold at three-fifths (verified).** Write L for the certified algebraic coexistence value Lambda(r). Then lambda_c(3/5,1)=L, approximately 0.0333869970987287. For 0<lambda<L the certified non-axis point has loss 7/75-2*(L-lambda)*r^2<7/75, since its interference magnitude is r>0. For lambda>L, any non-axis configuration with interference magnitude t>0 has loss at least 7/75+2*(lambda-L)*t^2>7/75 by the global certificate at L. The four optimal axes retain loss 7/75 at all lambda. Thus below L every minimizer is non-axis, at L the certified six configurations coexist, and above L precisely the four optimal axes minimize. This identifies the threshold without specifying which non-axis branch wins below it.
Milestone 3, verified interval and anchor persistence: see results/milestone-3-half-slice-intervals.md. Full half-slice classification remains open.
