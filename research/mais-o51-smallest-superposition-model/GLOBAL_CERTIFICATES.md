# Independently replayable global certificates

Updated 2026-11-30. Use Python 3.13.4 and the package versions in requirements-replay.txt. Run commands from this problem directory. Replay needs neither the local research harness nor the search generators. An exact computational certificate is a computer-assisted proof with the stated analytic dependencies; it is not a Lean proof or an external peer review.

| Parameters (S,I,lambda) | Global configurations | Replay command | Status |
|---|---:|---|---|
| (1/2,1,1/100) | 2 | `python experiments/reproduce_certificate.py` | verified |
| (1/5,1,1/200) | 4 | `python experiments/reproduce_asymmetric.py` | verified |
| (1/3,1,3987/1000000) | 4 | `python experiments/reproduce_third.py` | verified |
| (4/5,5,1/100) | 2 | `python experiments/reproduce_unequal.py` | verified |
| (3/5,1,exact Lambda(r)) | 6 | `python experiments/reproduce_coexistence.py` | verified |

The exact definition of Lambda(r) is in certificates/exact-tie-three-fifths.json. The independently replayed 51,313-leaf cover establishes four axis and two non-axis global configurations with exact loss 7/75.

Each frozen bundle lists SHA-256 hashes for its mathematical inputs and checker sources. Replays check package versions and hashes before and after proof checking, and write fresh reports only under experiments/output/. The versioned proof reports and isolated-replay records are under certificates/. Missing regions, unresolved leaves, invalid brackets, false positivity witnesses and unsupported symmetry exclusions must fail verification.

A nested local-candidate report intentionally says `global_optimality_verified: false`: it verifies only root existence, uniqueness and strict local minimality. The enclosing complete-cover report can say `true` because it additionally excludes every competitor. These are distinct proof scopes, not contradictory conclusions.

The exact-rule and source-correspondence suite is `python experiments/replay_milestone2.py`. Its frozen v2 report predates the additional global certificates above; its historical open-status fields are retained for provenance. It checks rational and algebraic axis certificates, exact ties, common-root lifts, singular-set proof rules, all 72 reconstructed source systems, and the original target cover. The generic 72-sector checker accepts a global claim only when all required proofs are supplied. A schema or successful unit test is never a substitute for those mathematical inputs.

Historical `global-*.json` reports are preserved but their original pruning counters are not replayable proof trees. Only the new scoped certificates in this table reinstate their corresponding claims. The full S=1/2 regularization slice and complete parameter-space phase diagram remain separate unverified research obligations. No novelty claim follows from reproducibility.

Run all five cases and the supporting exact-rule checks with `python experiments/replay_global_suite.py`. Each individual bundle also passed file-isolated replay. The isolated replay reports supersede the preliminary status paragraphs inside the two frozen proof notes.


**Exact disappearance threshold at three-fifths (verified).** Write L for the certified algebraic coexistence value Lambda(r). Then lambda_c(3/5,1)=L, approximately 0.0333869970987287. For 0<lambda<L the certified non-axis point has loss 7/75-2*(L-lambda)*r^2<7/75, since its interference magnitude is r>0. For lambda>L, any non-axis configuration with interference magnitude t>0 has loss at least 7/75+2*(lambda-L)*t^2>7/75 by the global certificate at L. The four optimal axes retain loss 7/75 at all lambda. Thus below L every minimizer is non-axis, at L the certified six configurations coexist, and above L precisely the four optimal axes minimize. This identifies the threshold without specifying which non-axis branch wins below it.


Milestone 3 (verified, computer-assisted). For S=1/2 and I=1 the global minimizer counts on (0,T), {T}, (T,u), and [u,infinity) are respectively 2, 6, 4, and 4. T is the unique symmetric/asymmetric loss crossing isolated in certificates/half-continuum-cross.json, approximately 0.0232982551. The disappearance threshold is exactly u=5*sqrt(10)/48-235/768 with continuous approach from the asymmetric side. The endpoint proof and the continuum checks replace the legacy fixed-point anchors. See results/milestone-3-complete-half-slice.md and experiments/replay_half_slice.py. The varying-S and unequal-importance diagrams remain open.
