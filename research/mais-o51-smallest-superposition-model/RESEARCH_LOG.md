# Research log

2026-11-30. Milestone 2 is complete for the five stored fixed-parameter global certificates. All five passed isolated replays. The newly closed unequal-importance case has exactly two global configurations (49,058 leaves). The exact coexistence case has four axis and two non-axis global configurations attaining 7/75 (51,313 leaves). See GLOBAL_CERTIFICATES.md for commands and scope. The full regularization slice and parameter-space classification remain open. This record supersedes older status entries below.


2026-11-30: regenerated the asymmetric fifth global proof. Initial depth-28 cover retained 2052 leaves. Individual-gradient refinement was inefficient; an exact rational gradient-combination rule resolved all 42 sampled pending boxes. Resuming with that rule required only 874 additional nodes. Independent replay checked all 28,493 final leaves and proves four global configurations. A separate 19-file isolated replay passed 12 tests and full verification with unchanged inputs. This closes the missing payload for this fixed triple only. See results/asymmetric-fifth-independent-proof.md.

2026-11-30: implemented exact common-root lifts with completeness checks, polynomial proof trees covering singular sets and interfaces, and a source-bound 72-sector global certificate contract. Verified both fully active target systems and the full algebraic T11 axis family. V2 isolated replay passed 80 tests and the full target proof with unchanged hashes. Historical global reports store pruning counts rather than proof trees; regeneration of those proof payloads remains the concrete Milestone 2 obstruction. See results/exact-coverage-and-lifts.md.

2026-11-30: Milestone 2 continuation: independent exact root/equality/component-identity rules, rational T11 family replay, and exact feasible stationary tie at S=3/5,I=1. Supplementary isolated bundle passed 38 tests with unchanged inputs. Disproved the legacy curve sampler's coverage claim using a vertical stationary curve; retained the heuristic with unverified status and made unsupported fallback routes return UNRESOLVED. General interface/singular coverage remains open. No global coexistence or milestone completion claimed. See results/milestone-2-audit.md.

2026-11-29: saved a compact local handoff and began Milestone 2 (reproducibility, before the half-slice milestone). Added pinned dependencies, source/input hash manifest and standalone replay runner. Removed replay writes to proof inputs. Full isolated-file replay passed in 114.34 seconds; frozen inputs unchanged. Five integrity/environment rejection cases passed. General certificate families remain open. See REPRODUCIBILITY.md.

2026-11-29: Milestone 1 COMPLETE by independent full-domain replay (T42). The target (1/2,1,1/100) has exactly two symmetric opposite-sign global configurations. All 35,090 leaves replayed at 60-digit Arb precision with exact rational coverage, exact algebraic stationary-point verification and interval strict convexity. Zero unresolved leaves; missing coverage and invalid brackets rejected. See results/milestone-1-independent-proof.md and certificates/target-milestone1-replay.json. This supersedes the target's earlier UNRESOLVED status only. Next: independently certify the full half-slice.

2026-11-29: resumed global verification. Repaired check_global_certificate.py so candidate consistency cannot be returned as verified global optimality. The exact T11 axis route checks the complete axis orbit and biases. Adversarial test now rejects the historical false axis-only report, accepts a true high-regularization report and rejects altered biases. Proved T40's target interference window using a new rational-coordinate witness and universal scalar bounds; exact verification passed. Full target global coverage remains unresolved.

## 2026-11-28 — first master-directive iteration

Read the supplied directive and existing scalar, chamber, Peano and exhaustive-reduction proofs. Reused the already audited moments, axis, existence, local coefficients and exact witnesses; did not rediscover them. Reverified the full 72-system generator. The updated theorem register distinguishes older checks from new verification; a fresh independent audit of every Lean proof term has not been performed.

Established explicit compact bounds containing every global minimizer, universal uniqueness of the negative-sign optimal bias, the independent moment identity F=q/3+M-partial_a M, and the reverse stationary parameter formulas. Proved regularization concavity/monotonicity, optimizer interference ordering and precise quotient/coexistence statements. No structural conjecture was disproved in this iteration. Positive-sign bias uniqueness remains open.

Implemented a rational-input exact bias subsolver with algebraic root enumeration, exact comparisons and fail-closed unresolved states. Five independent derivative-substitution checks passed. Implemented exact rational interval utilities.

At the first target triple, solved the complete equal-magnitude opposite-sign family: a=c=r with r approximately 0.779938, bias given by the certificate's rational function, and objective approximately 0.09092892496105. This is an EXACT_COMPUTATIONAL_CERTIFICATE for a restricted family. It is not Milestone A, and no claim about asymmetric or same-sign global competitors follows.

Attempted a four-variable exact Groebner basis for the negative-sign (++-+,++-+) system at the target triple. The bounded process timed out at 60 seconds and was terminated by its parent subprocess controller. The output is explicitly UNRESOLVED. Avoid unbounded repetitions; next use bias uniqueness/parameter elimination or certified subdivision and local root isolation.

Potential research contributions: universal opposite-sign bias uniqueness, explicit compact domain and the restricted-family algebraic certificate are useful components of the eventual classification. No originality or publication-readiness claim is made without a literature review and independent audit.

Next highest priority: certify all remaining competitors at the target triple. The completed rational bias elimination and restricted-family optimum supply inputs; the unavailable full real-algebraic backend and unresolved multivariate comparison remain limitations.

Follow-up verification in the same iteration: added experiments/check_symmetric_certificate.py, deriving the loss from the independent moment formula. It checks total positive-root counts, disjoint isolating intervals, mandatory and sufficient bias back-substitution, chamber feasibility and exact objective intervals. Replay passed. Initial coefficient-domain mismatch in polynomial reduction was repaired by explicitly using QQ; no mathematical claim depended on the failed run.


## 2026-11-28 — Phase 2 certified fixed-parameter global solver completed

Completed Phase 2 Tasks 2.1–2.4 across `algebraic/unified_loss.py`, `solver/algebraic_core.py`, `algebraic/exact_elim.py`, `solver/certified_global.py`, `experiments/check_global_certificate.py`, and `experiments/test_phase2_solver.py`.

Verified Task 2.1 independently (`experiments/verify_task21_truncated_power.py`, `PASS [1/5]..[5/5]`): `truncated_power_M`, `chamber_loss`, and `exact_loss_all_regimes` match all 12 chambers, first derivatives, interfaces, and `z->0+-`, `a->0+`, `(a,z)->(0,0)` limits.

Identified and repaired several subtle defects during Phase 2 development and testing:
1. Repaired pre-existing sign bug `(1 - alpha + z)*mu` -> `(1 - alpha - z)*mu` for negative interference (`z = -t`) across `_small_t_tail_polynomials`, `_generate_local_witness`, `_G_lower_point`, `_enclose_bias_neg`, `_enclose_biases_pos`, and `_eval_L_taylor`.
2. Avoided python-flint Arb midpoint-zero `[+/- r] ** int = nan` defect by introducing binary exponentiation `_arb_pow_int` and exact interval squaring `_arb_sq`, and eliminated catastrophic `(1 - S)*th` and `k^2 - c*k` interval cancellation in `_certify_small_t_tail` via completed-square decomposition and exact convexity bounds on `C_red(theta)`.
3. Fixed global `flint.ctx.dps` precision leakage across sequential solves, added `_refine_alg_sym_loss` multi-branch enclosure filtering (`b_ref_bounds`) plus lazy FLINT resultant `_alg_sym_minpoly_qq` for algebraic coexistence equality proofs, fixed `.is_zero` property vs method call in `_analyze_pos_dim_curve`, and capped high-degree bivariate resultant factoring in `certify_root_algebraic_match`.

Executed full end-to-end suite `experiments/test_phase2_solver.py` (`ALL PHASE 2 CHECKS PASSED`, exit 0), saving and CLI-replaying certified artifacts `certificates/global-half-1-001.json`, `certificates/global-coex-3_5-1.json`, `certificates/global-asym-1_5-1.json`, `certificates/global-duality-4_5-5.json`, and `certificates/global-near-multiphase-1_3-1.json`, verifying exact tricritical (`c3=0, c4_red>0`) tail cutoff `6.103515625e-05`, positive-dimensional curve constancy, repeated/dead-boundary/vanishing-LC/continuous-bias degeneracies, and fail-closed `UNRESOLVED` behavior. See `results/phase2-certified-solver.md`.

## 2026-11-28 — Milestone 3.2 (Milestone B) & Task 4.2 completed at S=1/2, I=1

Completed the full 1D regularization slice classification for $S = 1/2, I = 1, \lambda \in (0, \infty)$ and large-$t$ fixed-interference envelope $H_{1/2,1}(t)$ in `phase_diagram/half_slice_solver.py` and `experiments/verify_half_slice.py` (`456.38s`, exit `0`).

Established theorems `T35`–`T36` in `THEOREMS.md` and `results/milestone-B-half-slice.md`:
- Proved `lam_sym < lam_loc*` (`0.023298259331...` root of deg-7 minimal polynomial vs `-235/768 + 5*sqrt(10)/48 = 0.023414339600...`), so asymmetric `S-I` preempts `S-II*` at `lam_tr in [0.0232982551 +/- 1.51e-11]` (`6` global minimizers) before continuous disappearance at `lam_c(1/2, 1) = lam_loc*(1/2, 1)`.
- Encountered and resolved three subtleties during rigorous Arb proof development: zero-endpoint ball `sqrt` producing `nan`, negative optimal bias `b1` at large positive slope $k > q$ in `-+-+` requiring `P0 + t*rem` / centered gradient checks over $(t, k, \theta)$, `++--` interface crossing at $b_2 = 0$ ($c < t$) in centered $\psi''(\eta)$, and cancellation of the linear $H'_{\text{sym}}(m_t)\,\Delta t$ term in `E_0 - H_sym` differences.
- Next priority: **P0 item 4** (positive-sign bias branch classification), **Milestone 3.3 / Phase 5** (exact codimension-1 curves $S_{\text{tri}}, S_1, S_2, S_A, S_B$, `I=1` equal-importance classification, and exact disappearance threshold $\lambda_c(S, I)$).


## 2026-11-28 — Positive-sign bias structure P0 #4 resolved (`T37`–`T38`)

- Disproved unrestricted positive-sign bias uniqueness via exact rational/algebraic witnesses (`Witness A–D` in `experiments/certify_positive_bias_structure.py`), including an exact degree-6 algebraic double-global-minimum tie at $(S, \alpha, \beta) = (7/10, \alpha_{\text{tie}}, 7/10)$ between `--++` and `++++`.
- Proved complete global classification & Sublevel Uniqueness (`T38`): exact elementary SOS identities establish $F_S(\alpha, +\beta, b) > v(S)$ identically on $\{\alpha + b \le 0\}$ (`----`, `---+`, `--++`), while $\partial_b^3 F > 0$ on $(-\alpha, 0)$ yields at most one lower minimum and at most one upper minimum globally, and **a unique optimal bias inside $\{\alpha+b > 0\}$ whenever $\Phi_S(\alpha, +\beta) \le v(S)$** (satisfied by both features at every global minimizer across all $(S, I, \lambda)$ via `T07`).
- Next priority: analyze optional `L5c-rem` (`P1 #7`) / shape-eliminated threshold quotient (`Phase 5`), then execute Milestone 3.3 (`I=1` 2D phase diagram) and general `(S, I)` thresholds.
2026-11-28 publication audit: reviewed T01-T38; exact adversarial counterexamples established checker insufficiency and T38 boundary defect. See results/publication-audit-2026-11-28.md. Scalar, foundations, local, symmetric, positive-bias, truncated-power and Lean checks passed; global coverage and novelty remain unverified.


## Independent certificate update — 2026-11-30

Verified: the near-transition triple (1/3,1,3987/1000000) has exactly four global configurations; its independently replayed cover has 47,348 leaves and no unresolved region (certificates/third-3987-global-replay.json). The new two-sign small-t exclusion at S=3/5 is proved in results/coexistence-small-interference-proof.md and replayed by check_coexistence_tail.py; it is not a global coexistence certificate. Historical claims outside these scopes remain subject to the earlier audit downgrades.


Milestone 3 (verified, computer-assisted). For S=1/2 and I=1 the global minimizer counts on (0,T), {T}, (T,u), and [u,infinity) are respectively 2, 6, 4, and 4. T is the unique symmetric/asymmetric loss crossing isolated in certificates/half-continuum-cross.json, approximately 0.0232982551. The disappearance threshold is exactly u=5*sqrt(10)/48-235/768 with continuous approach from the asymmetric side. The endpoint proof and the continuum checks replace the legacy fixed-point anchors. See results/milestone-3-complete-half-slice.md and experiments/replay_half_slice.py. The varying-S and unequal-importance diagrams remain open.


Milestone 4 progress (verified): the full half-slice phase sequence persists for S in an open interval about 1/2. Its two analytic boundaries both increase locally, and the intervening asymmetric phase narrows. Global axis/symmetric coexistence persists on the disappearance curve near S=3/5. The set of sparsities with threshold coexistence has at least one boundary point strictly between 1/2 and 3/5. The interval radii and the full equal-importance diagram remain open. See results/milestone-4-local-phase-boundaries.md.
