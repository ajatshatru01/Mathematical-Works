# Independent certificate reproduction

Milestone 2 work began 2026-11-29. The current replay bundle covers the completed Milestone 1 target only: S=1/2,I=1,lambda=1/100. A general arbitrary-parameter certifier, including singular components and exact coexistence, is not yet complete.

## Replay the target

Use Python 3.13.4 (the tested version) with the versions in requirements-replay.txt. Only SymPy, python-flint and mpmath are required for this replay. The local harness, SciPy, Lean, numerical optimizer, and certificate generator are not required. In an independently prepared environment, install those dependencies using your normal package-management process. No installation is performed by the replay command.

From this problem folder:

    python experiments/reproduce_certificate.py --integrity-only
    python experiments/reproduce_certificate.py

From the repository root, prepend research/mais-o51-smallest-superposition-model/ to the script path. Paths are resolved relative to the script, not the working directory. Run without Python -O or PYTHONOPTIMIZE, because some exact algebra checkers use assertions.

The bundle manifest certificates/target-replay-bundle-v1.json pins every direct replay source and mathematical input by SHA-256, plus the package versions. The runner checks those hashes, invokes the complete replay, verifies the mathematical success result and exact parameter triple, then checks that the inputs have not changed. It writes a fresh report only under experiments/output/target-replay-result.json, which is locally ignored. Stored proof inputs and historical replay reports are not rewritten. The new report records the environment and bundle hash.

Hashes establish byte identity, not mathematical truth or author authenticity. The actual proof still requires the exhaustive mathematical checker and the analytic arguments in results/milestone-1-independent-proof.md. A changed file requires explicit review and a new bundle version, not automatic acceptance of a regenerated hash.

## Rejection and remaining work

experiments/test_reproducibility.py rejects changed source bytes, duplicate entries, directory traversal and an unpinned checker. The mathematical checker separately rejects unresolved leaves, missing root boxes, invalid cuts, unproved exclusions and invalid bias brackets. The bundle wrapper must propagate any replay failure.

Milestone 2 remains open until this contract is extended to the general certificate families: explicit parameter/schema validation; independently checkable root existence and uniqueness; exhaustive interfaces and singular components; exact equality at coexistence; and adversarial tests for each accepted proof rule. Target success must not be generalized to unverified parameter triples.
