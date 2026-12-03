# Audit of updated theorem and publication claims

Superseding result, 2026-11-29: the target triple (1/2,1,1/100) is now independently proved by a NEW complete domain-cover replay, T42. See milestone-1-independent-proof.md. This resolves the verification gap for that triple only; the original checker-insufficiency finding remains valid historically, and the other global/slice claims still need verification.

Date: 2026-11-28. Scope: theorem register T01–T38, new positive-sign bias manuscript and certificate program, global certificate checker and selected solver paths, and the half-slice proof dependencies. This is an adversarial internal audit, not external peer review or a complete line-by-line verification of the new global solver. Original manuscripts and certificates are preserved.

## Verdict

There is a substantial defensible collection of partial mathematical results. It is not justified to describe all 38 entries as independently verified, unique discoveries, or a completed solution of MAIS-O51. In particular, T32–T36 require additional verification before publication as certified global classifications. This audit does NOT disprove the proposed numerical phase sequence.

Novelty remains unverified for each proposed new theorem. A bounded literature search can identify overlaps and promising distinctions, not establish universal priority.

## Confirmed defects

### A1. The independent global checker is insufficient (verified counterexample)

`experiments/check_global_certificate.py` checks reported coordinates, chamber compatibility, interval loss consistency, interval gradient containment and symmetry partners. It does not replay the domain-covering subdivision, excluded boxes, small-interference tail proof, or all root isolation certificates. Gradient intervals containing zero do not prove existence of a simultaneous stationary root. Overlap of losses does not prove equality at coexistence.

An adversarial test copies the axis-only certificate at lambda_loc, changes lambda to 1/100 and deletes sector/tail information. The checker still returns `verified: True`. Yet at S=1/2,I=1,lambda=1/100 the rational configuration

    (w1,w2,b1,b2)=(1,-1/10,1/40,109/400)

has objective minus axis value exactly -4741/30720000. Therefore the accepted axis-only assertion is false. This establishes failure of checker sufficiency, not failure of every solver output.

Consequence: T33–T34 and the anchors supporting T36 cannot receive independent global verification from this checker. T35 needs its own continuum-cover audit. T32's fail-closed and exhaustive guarantees remain unverified by this review. A repair must replay coverage and exclusions, existence/uniqueness of isolated roots, exact ties, and interfaces; verifying only retained candidates is insufficient.

### A2. T38's ordinary second-derivative assertion is false at an allowed minimizer

Take S=1/2, alpha=beta=1/2. At b=0,

    F=5/96 < v=5/48, F'=0,
    F''(0-)=3/2, F''(0+)=2.

Thus the ordinary second derivative does not exist. This is a strict local minimum at a permitted interface, not an excluded case. The uniqueness proof can retain its conclusion by stating positive curvature in chamber interiors and positive one-sided curvatures at b=0. Do not publish T38 verbatim.

### A3. Printed SOS identity is missing a factor

In `results/positive-sign-bias-structure.md`, the displayed right side for the ---+ barrier needs an overall factor q. At S=1/2,alpha=beta=1,b=-1 the printed left side is 1/2 while the printed right side is 1. The certificate code already includes q, so this is a manuscript error, not a failure of the lower barrier.

### A4. Scope and terminology corrections

The dead interval b<=-alpha-beta is constant, so it contains infinitely many non-strict local minima. Statements saying 'at most one lower local minimum' must exclude the dead plateau or say strict/nondead minima. This does not affect the sublevel theorem because the plateau lies above v.

The sublevel theorem must say: **if the sublevel F<=v is nonempty**, the global minimizing bias is unique. It must not imply this sublevel is nonempty for every alpha,beta.

The global bound F_i<=v follows from comparison with the feasible axis configuration AND nonnegativity of the other error and penalty. T07 alone is not the full justification.

## Established result map and novelty assessment

Here 'verified' means an auditable analytic argument or the stated reproducible exact computation, not a claim that the whole theorem is formalized in Lean. Detailed assumptions remain those in the cited source files.

| Register entries | Audit conclusion | Research contribution assessment |
|---|---|---|
| T01–T03 | Verified elementary moments, symmetries and scalar reduction | Background; do not claim these as novel discoveries |
| T04–T05 | Established positive-regularization existence and exact axis optimum, with the earlier compactness proof | Useful foundations; novelty not established |
| T06–T10 | Verified scalar optimum/lower bound, residual sign structure, stationary interference derivative and bias bounds; scalar identities freshly rerun | Model-specific lemmas; possible supporting contributions |
| T11–T13 | Verified global axis-only bound, explicit lower bound and sharp sparse-limit constant; exact identities freshly rerun | Strong candidate contribution, especially the matching asymptotic limit |
| T14 | Established corrected Peano identity on its stated midpoint domain | Conditional comparison lemma; not all-sign elimination |
| T15 | Lean algebraic components only; actual declarations, hypotheses and source correspondence control scope | Verification support; not a formalized full phase diagram |
| T16, T25, T31 | Exact loss representation and chamber formulas; independent moment identities rerun; extended-limit suite separately tracked | Useful explicit formula, but exact piecewise integration is prior methodology; avoid three novelty claims for overlapping results |
| T17–T19 | Verified local coefficients and exact admissible cubic-zero/quartic certificate; rerun passed | Candidate local bifurcation contribution; no inference of a global tricritical point |
| T20 | Exact axis-beating witnesses; one independently recomputed in this audit | Certifies feasible improvements only, not global winners |
| T21–T22 | Analytic finite critical-value reduction as previously stated | Standard semialgebraic methodology applied to this model; not a completed root-selection algorithm |
| T23–T24 | Verified explicit global-minimizer bounds and negative-sign bias uniqueness; derivations reread and checks rerun | Negative-sign bias uniqueness is a promising model-specific theorem |
| T26 | Verified stationary parameter identities | Supporting parametrization; no sufficiency for optimality |
| T27–T28 | Verified regularization monotonicity/concavity and threshold/coexistence characterization | Mainly standard optimization structure, not a novelty centerpiece |
| T29 | Exact bias enumeration on successful supported inputs; recorded sample checks rerun | Useful computational component; distinguish implementation from a universal termination theorem |
| T30 | Restricted equal-magnitude opposite-sign global minimum at (1/2,1,1/100); independent moment replay freshly passed | Exact restricted-family result; full-network optimality not established by this certificate |
| T32 | Unverified universal certification/fail-closed guarantee in this audit | Substantial implementation, needs proof of every pruning rule and independent proof replay |
| T33–T34 | Submitted global outcomes remain unverified by an independent exhaustive checker | Potential publishable fixed-point results after coverage verification; not disproved here |
| T35–T36 | Unverified as complete global-envelope/slice theorems in this audit | Potential strongest contribution, but global dependencies and continuum coverage must pass audit |
| T37 | Positive-bias counterexample suite rerun successfully; exact tie mechanism and chamber comparison reviewed | Strong candidate counterexample result: unrestricted uniqueness fails |
| T38 | False as literally written because of A2; corrected uniqueness and barrier conclusions supported by analytic sign/curvature proof and rerun identities | Promising theorem after statement and manuscript corrections; novelty unverified |
| T39 (added after audit) | Verified analytically: unequal importance excludes equal-magnitude opposite-sign global minimizers by unique biases, signal-derivative negativity and a fixed-interference variation | Clean model-specific proposition; novelty unverified |

## Results suitable for a carefully scoped partial-results manuscript

1. Let q=1-S, v=q/3-q^2/4. For every admissible S,I and lambda>=min(1,I)v, only optimal axes minimize. The endpoint equality is included.
2. For each fixed I>0, lambda_c(S,I)/(1-S) tends to min(1,I)/3 as S tends to 1, and lambda_c/(min(1,I)v) tends to 1. This is a global matching-bound theorem, not numerical extrapolation.
3. For every alpha,beta>0 and S in (0,1), negative-sign bias optimization has a unique global optimum and unique nondead stationary point.
4. Positive-sign bias optimization need not have a unique global optimum; the degree-six algebraic tie in T37 gives a concrete exact counterexample. This does not assert multiplicity below v.
5. Corrected positive-sign sublevel uniqueness: if min_b F(alpha,+beta,b)<=v, the global minimizing bias is unique and exceeds -alpha. Use one-sided curvature at the b=0 interface. The lower-region F>v barrier is part of this theorem.
6. The corrected local expansion, admissible cubic-zero polynomial and positive reduced quartic are local results, with exact certificates.
7. The explicit loss formula, compact domain, stationary reduction and restricted symmetric-family certificate can form reproducible supporting material.

These can be presented as results of this investigation with honest attribution and verification labels. None is certified 'unique in the literature' by this audit. The full three-parameter problem remains open in the workspace.

## Prior-art comparison (live search, 2026-11-28)

Searches included: 'smallest superposition model MAIS O51 exact phase diagram'; 'toy models superposition two features one hidden dimension mathematical phase transitions ReLU proof'; 'superposition interference penalty phase diagram'; 'superposition bias uniqueness toy model'; and 'Dynamical versus Bayesian phase transitions Chen Lau Murfet'. The focused penalty/uniqueness searches supplied no directly matching theorem in the inspected primary sources. This is not evidence of exhaustive absence.

- **Elhage et al. (2022), Toy Models of Superposition**, September 14, arXiv:2209.10652, sections 'Superposition as a Phase Change' and 'Comments & Replications'. Existing work already studies the two-feature/one-dimension model and phase changes. McGrath's included contribution computes exact expected losses **ignoring biases**, with additional same-sign minima. This differs materially from free-bias optimization with the particular quartic interference penalty. Do not describe exact loss computation or the existence of phases themselves as new. [Primary source](https://transformer-circuits.pub/2022/toy_model/index.html).
- **Chen, Lau, Mendel, Wei and Murfet (2023), Dynamical versus Bayesian Phase Transitions in a Toy Model of Superposition**, arXiv:2310.06301, section 3.1, equations (1)–(3), pp. 3–4 in the inspected author PDF. Their population model samples one uniformly selected coordinate axis, a high-sparsity model; it is not the finite-S independent product law here. Their Bayesian complexity parameter must not be confused with this interference-penalty coefficient. This is related exact-loss/phase literature, not verification or disproof of these specific theorems. [Author manuscript](https://www.suswei.com/publication/chen-2023-tms/chen-2023-tms.pdf).
- **MAIS-O51**, official problem page, accessed November 28, 2026. It explicitly asks for the regularized global phase diagram and notes scalarization monotonicity is already available. Its description of earlier unregularized work is not itself a proof of a complete free-bias classification; compare the actual primary source. The page's 'open' label cannot establish priority for our work. [Problem statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md).
- **Guo, Liu and Gore (2026), Emergent phases of superposition: from partial to full representation**, arXiv:2609.36455, submitted September 29. Search located a recent width-driven phase study. Only the abstract/index was inspected; theorem-level overlap is **unverified**, and it is not used to clear novelty. [Index](https://arxiv.org/abs/2609.36455).

Outstanding novelty work: inspect additional papers and citation chains, especially free-bias exact analyses and regularization variants; compare exact distribution, penalty, quantifiers, and equality cases. Prepare a theorem-by-theorem prior-art table before using 'first' or 'new'.

## Reproduction and release obligations

New adversarial script: `experiments/audit_publication_claims.py`. Run with the repository `.venv/Scripts/python.exe`; it proves A1–A3 using exact arithmetic and leaves original certificates unchanged. Environment: Python 3.13.4, SymPy 1.14.0; python-flint/Arb used by existing certificate suite.

Fresh successful runs: `verify_scalar_reduction.py`, `verify_directive_foundations.py`, `verify_local_coefficients.py`, `check_symmetric_certificate.py`, `certify_positive_bias_structure.py`, and `audit_publication_claims.py`. Passing positive-bias tests did not catch A2 because they check the curvature jump but do not test the universal theorem statement against a minimizer located at that jump.

The long global and half-slice generation suites were not rerun: regenerating a solver's success report does not repair the independently demonstrated checker gap. This audit prioritizes proof obligations over reproducing an unsupported certification label. No assertion of Phase 1 health is made.

Final additional checks: `verify_task21_truncated_power.py` passed all five suites, including independent integrals and axis limits. `lake env lean ../research/mais-o51-smallest-superposition-model/formal/MaisO51.lean` from `formal/` exited successfully; all 21 printed axiom audits listed only propext, Classical.choice and Quot.sound. This verifies the encoded algebraic declarations, not the new global solver or T37–T38 as full Lean theorems.

Before releasing the global claims: repair theorem statements; implement replayable domain-cover and exclusion certificates; prove all branch/interface pruning rules; certify exact equalities rather than interval overlap; rerun adversarial checks and full dependent certificates; freeze code/input/certificate hashes; obtain a cold mathematical review. A partial-results manuscript need not wait for the full MAIS-O51 solution, but must clearly exclude unverified global conclusions. No external publication was performed.
