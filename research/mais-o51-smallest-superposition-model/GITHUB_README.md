# MAIS-O51 research files

Milestone 1 was completed on 2026-11-29 for (S,I,lambda)=(1/2,1,1/100) using a new complete independently replayed exclusion cover. See [the proof](results/milestone-1-independent-proof.md) and [the compact replay report](certificates/target-milestone1-replay.json). There are exactly two global configurations, related by simultaneous weight sign reversal. The full half-slice and parameter-space problem remain open under independent audit. Large cover JSON files are proof artifacts: read the compact report first.

This folder contains a work in progress on the regularized two-feature, one-dimension superposition problem. Start with `PROBLEM.md`, `THEOREMS.md`, `OPEN_PROBLEMS.md` and `results/publication-audit-2026-11-28.md`.

Analytic theorems include an axis-only bound for `lambda >= min(1,I) Var(X)`, a sharp sparse-limit threshold, uniqueness of the negative-interference bias, and an exclusion of equal-magnitude antipodal global minimizers when `I != 1`. The full three-parameter phase diagram is not established. The fixed-parameter global solver and half-slice report are included as research artifacts under audit; their existing replay checker does not independently certify exhaustive global coverage. The positive-interference bias theorem also needs a boundary-derivative wording correction, documented in the publication audit.

The included scripts and certificates support reproducibility. Historical solver outputs should not be quoted as independently certified global results without repairing and replaying their exclusion certificates. The local mathematical research harness is maintained separately and is not part of this research export.
