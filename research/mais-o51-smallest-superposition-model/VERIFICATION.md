# Verification record

## 2026-12-23 — Milestone 7 research-export replay

See the [independent export audit](results/milestone-7-export-audit.md)
and its [machine-readable replay plan](certificates/milestone-7-export-audit-v1.json).
The plan distinguishes proof replays, case comparisons and backend tests.

## 2026-12-23 — Strict-chamber singularity exclusions

Both final coverage lists are empty. See the [proof and component replay instructions](results/intermediate-singularity-bands.md).
From experiments run the following with assertions enabled.

    python check_common_completion.py complete
    python audit_strict_join_intervals.py

These are assembly checks. They rely on the component replays for the
inequalities. The second check independently tests integer endpoints
and rejects omissions, overlaps and duplicate leaves. The combined
result covers both strict chambers for positive penalty and importances.
The singular mixed/common seam example is outside this exclusion.

2026-12-03. The independent whole ray at S=3/5,I=9/10 passed
`check_unequal_three_fifths_ray.py --report`: 27 panels, 2,065 exclusion leaves,
strict convexity in every retained box, threshold replay, compact-domain
bounds, missing-coverage and false-axis-optimum rejection, and six direct
integration comparisons. See `certificates/unequal-three-fifths-ray-replay.json`
for versions and core hashes. The selector, phase-label, exact-quantifier, and
physical restricted-event controls also passed. They are not a completed
unrestricted selector comparison. No full harness suite, new Lean proof,
research-only export replay, or external audit is claimed. The full Milestone
6 classification remains open; see `results/milestone-6-phase-atlas-status.md`.


Milestone 3 (verified, computer-assisted). For S=1/2 and I=1 the global minimizer counts on (0,T), {T}, (T,u), and [u,infinity) are respectively 2, 6, 4, and 4. T is the unique symmetric/asymmetric loss crossing isolated in certificates/half-continuum-cross.json, approximately 0.0232982551. The disappearance threshold is exactly u=5*sqrt(10)/48-235/768 with continuous approach from the asymmetric side. The endpoint proof and the continuum checks replace the legacy fixed-point anchors. See results/milestone-3-complete-half-slice.md and experiments/replay_half_slice.py. The varying-S and unequal-importance diagrams remain open.


2026-11-30. Milestone 2 is complete for the five stored fixed-parameter global certificates. All five passed isolated replays. The newly closed unequal-importance case has exactly two global configurations (49,058 leaves). The exact coexistence case has four axis and two non-axis global configurations attaining 7/75 (51,313 leaves). See GLOBAL_CERTIFICATES.md for commands and scope. The full regularization slice and parameter-space classification remain open. This record supersedes older status entries below.


## Asymmetric fifth isolated replay — 2026-11-30

The NEW compact-window, stationary-root and exhaustive-cover proof passed. Original full replay: 50.019 seconds. Clean 19-file copy: six exact kernel comparisons, uniform local convexity, 5 root tests and 7 cover tests, then full replay in 68.456 seconds; all pinned input hashes unchanged. There are 28,493 leaves: scalar 438, orientation 262, loss 27,162, positive-bias coverage 118, exact rational gradient combinations 511, and local containment 2. Zero pending leaves. This proves precisely four global configurations at (1/5,1,1/200). Existing pinned Python environment was reused; no fresh dependency installation is claimed. See certificates/asymmetric-fifth-isolated-replay.json. The user also supplied a successful 44.906-second replay transcript; that is a reported rerun, not an external proof audit.

## Exact coverage and lifts v2 — 2026-11-30

From an isolated 51-file folder, experiments/replay_milestone2.py passed 80 exact/adversarial tests, independently compared all 72 source objectives and four gradients, then replayed all 35,090 target leaves and exact candidate checks. Tests took 48.529 seconds; target replay took 112.129 seconds. All 50 pinned source/input hashes remained unchanged. Used the existing pinned Python environment, not a fresh package installation. Report: certificates/milestone2-v2-replay.json; mathematical proof and limits: results/exact-coverage-and-lifts.md. Historical reports without exclusion trees remain unverified; no new full minimizer classification follows from the generic verification contract alone.

## Milestone 2 rules replay — 2026-11-30

The supplementary 22-file isolated bundle passed all 38 tests in 14.503 seconds using the existing pinned Python environment. Exact root/tie/component rules, rational T11 axes, the actual S=3/5 stationary tie, the vertical-curve counterexample and legacy replay guards were checked. All pinned inputs were unchanged. This is file isolation, not a fresh package installation. See certificates/certificate-rules-replay.json and results/milestone-2-audit.md. The rational axis tests also passed with Python -O; the legacy checker explicitly rejects -O. The original target bundle's 20 hashes still pass. Full target replay was not repeated because its inputs did not change. General exhaustive certification remains open; no full solver-suite or Lean verification is claimed for this update.

## Milestone 2: isolated target reproduction — 2026-11-29

The pinned v1 bundle contains 20 source/input files plus its manifest. Full replay from an isolated copy containing only those files passed in 114.34 seconds: the same 35,090 leaves and two global configurations, with all frozen inputs unchanged. The test used the existing Python 3.13.4 environment with SymPy 1.14.0, python-flint 0.9.0 and mpmath 1.3.0; this was file isolation, not a fresh OS or package installation. See REPRODUCIBILITY.md and certificates/target-reproducibility-test.json.

Integrity tests rejected changed bytes, duplicate paths, traversal, an unpinned checker and a mismatched package version. Replay no longer overwrites proof inputs or historical reports. The new bundle hashes supersede earlier source hashes for the two scripts changed to remove output side effects; historical manifests are retained. Milestone 2 remains OPEN for general parameters, exact coexistence and singular components.

## Milestone 1 independent global replay — 2026-11-29

- verify_task21_truncated_power.py: all five symbolic integration, kernel, derivative, interface and limit suites passed.
- verify_target_replay_kernel.py: six exact independent moment comparisons of full objective, gradient and Hessian passed; interval congruence proves positive definiteness throughout the fixed convex neighborhood.
- build_target_bias_cover.py and --resume: complete cover after refining the bounded initial attempt; numerical hints carry no proof authority.
- check_target_bias_cover.py: PASS in 112.21 seconds, 35,090 leaves, both signs, exact algebraic root/gradient/inclusion, rational witness and positive-bias identities. Zero unresolved leaves. Missing coverage and invalid brackets rejected. EXACT_COMPUTATIONAL_CERTIFICATE for the unrestricted target triple only.
- Arithmetic: rational split endpoints; python-flint Arb at 40 digits for generation and 60 for replay, plus SymPy exact algebra. No new Lean formalization is claimed.

See results/milestone-1-independent-proof.md. Earlier records remain historical; global claims outside this target have not been reinstated.

2026-11-28 environment: Python 3.13.4; installed SymPy, python-flint, Z3, SciPy and mpmath. SageMath, Singular, Maple, WolframScript and Reduce were not found. No packages were installed. Use `.venv/Scripts/python.exe` from the repository root.

| Command suffix under research/mais-o51-smallest-superposition-model/ | Observed result | Certification scope |
|---|---|---|
| experiments/algebraic_candidates.py | PASS: 36 rational integrations; all 72 polynomial/derivative correspondences | Existing generator reverified, not global root selection |
| experiments/verify_directive_foundations.py | PASS: independent moment identity, compact bound formulas, five exact bias optimizations and reverse stationary identities | Exact symbolic and algebraic checks; no numeric tolerance |
| experiments/certify_symmetric_milestone.py | PASS: five positive candidate roots, one feasible stationary root; strict axis comparison | Entire equal-magnitude opposite-sign family at first triple only |
| experiments/check_symmetric_certificate.py | PASS: separate checker using independent moment representation | Positive-root coverage, mandatory bias fiber, feasibility and exact objective comparison |
| solver/critical_values.py --timeout 60 | UNRESOLVED: Groebner timeout | No root or optimality claim |

The symmetric certificate stores rational root and objective intervals, a degree-seven polynomial and the bias rational function. Its generator derives resultants, verifies exact back-substitution modulo the irreducible factors, and checks all feasible objective intervals. A separate replay checker passed using the independent moment formula; it shares SymPy and rational interval primitives, so this is not a second theorem-prover implementation or external audit.

Existing Lean evidence: formal/MaisO51.lean compiled under Lean 4.19.0 during the preceding review; all 21 printed audits used only propext, Classical.choice and Quot.sound. This iteration does not claim a new Lean build or formal verification of T23–T34. See results/review-lean-output.txt. No full Phase-1 harness health claim is being made.

## Phase 2 verification runs — 2026-11-28

| Command suffix under research/mais-o51-smallest-superposition-model/ (or repo root) | Observed result | Certification scope |
|---|---|---|
| `experiments/verify_task21_truncated_power.py` | PASS `[1/5]..[5/5]` | Exact symbolic identity `M - d_a M`, interfaces, and all axis limits |
| `experiments/verify_directive_foundations.py` | PASS | Compact bounds, bias optimizations, reverse identities |
| `experiments/algebraic_candidates.py` | PASS | All 72 polynomial systems and 36 rational integrations |
| `experiments/test_phase2_solver.py` | PASS (`ALL PHASE 2 CHECKS PASSED`) | Tasks 2.1–2.4, degeneracies, tricritical tail, 9 certified global instances + 5 saved/replayed JSON certificates + IVT phase flip |
| `.venv\Scripts\python.exe -m pytest tests\test_optimization.py` | PASS (`1 passed in 5.54s`) | Optimization test standalone (note combined run after `test_constraint_solving.py` hits Windows `0xc0000008` in `scs` DLL import) |
| `.venv\Scripts\python.exe -m pytest --ignore=tests\test_optimization.py -k "not test_lean_build"` | PASS (`10 passed, 1 deselected in 20.28s`) | All remaining non-Lean root pytest tests; `test_lean_build` blocked in sandbox (`PermissionError` on `lake.exe`) |

## Phase 3 Milestone B / Task 4.2 verification runs — 2026-11-28

| Command suffix under research/mais-o51-smallest-superposition-model/ | Observed result | Certification scope |
|---|---|---|
| `experiments/verify_half_slice.py` | PASS (`ALL MILESTONE B / TASK 4.2 HALF-SLICE CERTIFICATES PASSED in 456.38s`) | Complete `S=1/2, I=1, lam>0` phase sequence: exact landmarks (`lam_sym` deg-7 poly), `C1`–`C5`, `lam_tr` bracket, plus CLI replays of `slice-half-1-lam_loc.json` and `slice-half-1-023.json` |
| `experiments/check_global_certificate.py certificates/slice-half-1-lam_loc.json` | PASS (`verified: True`, `AXIS_ONLY_OPTIMAL`) | Independent `unified_loss` replay of $\lambda = \lambda_{\text{loc}}^*(1/2, 1)$ endpoint |
| `experiments/check_global_certificate.py certificates/slice-half-1-023.json` | PASS (`verified: True`, `NON_AXIS_OPTIMAL`) | Independent `unified_loss` replay of $\lambda = 23/1000$ anchor |

## P0 #4 positive-sign bias structure verification — 2026-11-28

| Command suffix under research/mais-o51-smallest-superposition-model/ | Observed result | Certification scope |
|---|---|---|
| `experiments/certify_positive_bias_structure.py` | PASS (`ALL P0 #4 POSITIVE-SIGN BIAS STRUCTURE CERTIFICATES PASSED`) | Global $C^1$/$C^2$ jump checks, SOS proof of $F > v(S)$ on $\{a+b\le 0\}$, $\partial_b^3 F > 0$ on $(-a,0)$, Witness A–D (`deg 6` algebraic tie mod `poly_tie`) |

Boundary policy: closed chamber inequalities, exact interface values, and both signs retained. Algorithms raise UNRESOLVED rather than treating undecided comparisons as ties or declaring a nonzero-dimensional system empty. No numerical witness is called a global certificate.


## Independent certificate update — 2026-11-30

Verified: the near-transition triple (1/3,1,3987/1000000) has exactly four global configurations; its independently replayed cover has 47,348 leaves and no unresolved region (certificates/third-3987-global-replay.json). The new two-sign small-t exclusion at S=3/5 is proved in results/coexistence-small-interference-proof.md and replayed by check_coexistence_tail.py; it is not a global coexistence certificate. Historical claims outside these scopes remain subject to the earlier audit downgrades.
