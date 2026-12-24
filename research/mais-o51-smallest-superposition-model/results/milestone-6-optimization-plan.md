# Practical anchor-ray optimization and Milestone 6 plan

Target: obtain the unrestricted output of `solver/unequal_phase_atlas.py 3/5 9/10`
and compare it with the independent whole-ray certificate. Do not substitute
that certificate for the general selector's output. Full Milestone 6 remains open.

## Latest measured progress

**Current run:** the approved h1-first two-layer benchmark is active under
`experiments/output/projection-chamber0-h1-two-layers/`. Its first layer loaded
from the exact projection checkpoint in 0.694 seconds and reproduced the
42-polynomial hash below. The second layer eliminates h2, retaining r, gain
and lambda. Completed resultants and layers are checkpointed. No slower
reference benchmark was restarted. The benchmark now emits algebraic
completion before computing summary diagnostics, so expensive reporting is
distinguishable from unfinished projection. This supersedes the no-active-run
snapshot below; the full anchor ray has not yet been restarted.

**Superseding run status:** the user requested stopping slower reference runs.
The large SymPy resultant comparison and original h2 determinant benchmark
were stopped with partial logs retained; neither is a completed comparison.
The optimized h2 run finished successfully: projection 245.149 seconds,
137 polynomials, 67,062 terms, maximum remaining h1 degree 26. Its full
benchmark took 493 seconds including expensive summary generation. No benchmark
process remains active. Compared with the optimized h1 layer (10.799 seconds,
42 polynomials, 3,898 terms, remaining degree 20), h1 is the preferred candidate
for the next layer test, not yet a proved optimal whole-ray variable order.
Statements below that reference ongoing runs describe the earlier snapshots.

The first feasible chamber (++--,++-+) was benchmarked with both bias orders.
Eliminating h1 starts from a degree-4 boundary polynomial; eliminating h2
starts from degree 8. The completed h1 layer gives 42 polynomials, 3,898 terms,
and maximum remaining h2 degree 20. Its output hash is
`15b6fac6c2125ff8431502694d2909c5c6fc5d3b01b1c4658f59562dcb26f4d1`.

| Run | Projection-layer wall seconds | Verification |
|---|---:|---|
| Direct FLINT resultants, original determinant routine | 35.058 | Reference completed layer |
| Native polynomial determinant, reused resultant cache | 10.799 | Identical output hash |
| Reload completed projection checkpoint | 1.214 | Identical hash; cache-hit event |

These timings are for one layer, include differing cache states, and were
measured while other benchmarks were running. They are not an isolated backend
speed ratio or an estimate for the complete ray. The h2-order runs and the
large SymPy resultant reference are still in progress at this update. Their
logs are preserved under `experiments/output/`. No full ray was restarted.

`exact_determinant.py` now uses fraction-free Bareiss elimination directly over
FLINT rational polynomial rings. Row swaps account for sign, singular pivot
columns return zero, and every division explicitly checks a zero remainder.
Fourteen exact comparisons against SymPy passed, including singular matrices,
zero pivots, rational entries and seed-611 examples. The original determinant
path remains available with `MAIS_DETERMINANT_BACKEND=sympy`. Exact event and
restricted disappearance controls also passed after this change.

`projection_checkpoint.py` stores entire completed layers. Keys include exact
inputs, symbol assumptions, elimination variable, SymPy version, and hashes of
the projection/arithmetic implementation. Checksums, monomial validation and
atomic writes guard reuse. A separate test confirms no recomputation on a hit,
input separation and corrupt-cache rejection. `run_instrumented.py --cache-dir`
now enables both resultant and projection checkpoints.

The atlas accepts `--shape-order r,h2,h1` to eliminate h1 before h2. Shape
coordinates are recovered by symbol rather than array position, and outputs
declare the order for their root indices. Physical interface/value/swap tests
pass under both bias orders. The default order has not been changed on the
strength of one layer: the degree-20 remaining polynomial may alter the total
cost. The complete-layer measurements are produced by
`experiments/benchmark_ray_projection.py`; the local comparison record is
`experiments/output/projection-chamber0-h1-comparison.json`.

## Implemented changes and validation scope

1. The geometrically impossible (++--,++--) chamber is removed before moment
   construction. The exact identity and independent corner-inequality tests
   are in `check_chamber_feasibility.py`. The other seven charts are retained.
2. `exact_resultant.py` converts the rational multivariate polynomial directly
   into python-flint's `fmpq_mpoly` and computes its exact resultant. This avoids
   the SymPy resultant entry point while retaining all coefficients and every
   exceptional specialization. The reference path remains selectable with
   `MAIS_RESULTANT_BACKEND=sympy`; the new default is `flint`. No floating-point
   conversion is involved. The installed environment is SymPy 1.14.0,
   python-flint 0.9.0; basic SymPy ground arithmetic was already using FLINT.
3. Optional `MAIS_RESULTANT_CACHE` stores completed exact resultants using a
   canonical rational input representation. Checksums detect corrupted output;
   writes use atomic replacement. The cache is a local memo of arithmetic,
   not an independently verified proof certificate. Verification can disable
   it. `check_resultant_checkpoint.py` checks reuse, variable renaming and a
   deliberately corrupted result. A crash during an operation still loses
   that unfinished operation. Completed projection layers are now checkpointed
   as described in the latest update above.
4. `run_instrumented.py --cache-dir DIR` enables reuse between supervised runs.
   The supervisor also directs complete individual ray cells into
   `ray-cells.jsonl`, before the atlas finishes collecting its whole region.
   Stage, CPU and memory logs remain separate from mathematical results.

The exact event-cell, restricted physical phase-label and disappearance-selector
controls passed with the new resultant path. The backend comparison uses seed
610, zero and constant inputs, shared factors, rational coefficients, leading
coefficient degeneration, eight generated examples, and two real chamber
polynomials with the other variables left symbolic. The first thirteen cases
passed exact equality. In the first real chamber case FLINT took about 3.73 s;
the SymPy reference comparison was still running at the time of this note.
The complete comparison is pending; no whole-ray speedup or completion estimate
is claimed. Its live logs are in
`experiments/output/resultant-backend-check/`. No full ray was restarted here.

## GPU assessment

The current bottleneck is symbolic elimination over exact rational polynomial
rings, not dense floating-point matrix multiplication. The installed path is
CPU SymPy/FLINT/Z3 code; moving arrays to a GPU will not accelerate those calls.
GPU modular arithmetic would require a separate implementation with exact
reconstruction and validation. That is not the first optimization to pursue.
Direct exact polynomial routines and reduced projection size offer a more
immediate route. The machine reports 12 logical CPUs; independent chamber
projections may eventually use several processes, after measuring their memory
requirements. Adding parallelism does not cure polynomial growth.

Primary documentation checked: python-flint 0.9.0 `fmpq_mpoly.resultant`,
https://python-flint.readthedocs.io/en/latest/fmpq_mpoly.html ; SymPy domain
matrix/backend notes, https://docs.sympy.org/latest/modules/polys/domainmatrix.html .

## Ordered next steps

1. Finish the ongoing exact backend comparison. Treat any disagreement as a
   correctness failure. Add full first-projection comparisons on feasible
   chambers so resultants, factorization and subresultant handling are tested
   together. Preserve degree-loss, repeated-root and interface controls.
2. Benchmark feasible chambers separately with diagnostic logs and checkpoints.
   Compare elimination orders on the same input. Require exact cell-selection
   agreement, not only a faster algebraic calculation. Profile determinants
   and factorization after resultants are accelerated; do not assume the
   bottleneck has disappeared.
3. Add resumable projection-stage checkpoints and bounded CPU parallelism only
   after the serial profile is understood. Keep the common gain comparison:
   independently solving chambers is not enough to certify global winners.
4. Run the full optimized anchor ray with no arbitrary timeout. Compare every
   open interval and section, labels, counts and recovered minimizers against
   the separate Bernstein proof. Expected pattern: one sign orbit below C,
   no internal transitions, four configurations at C, and two axes above C.
5. Obtain an unequal-importance ray with a genuine internal exchange and one
   with a chamber change. Build separate certificates for both. The current
   anchor has neither, so it cannot validate those parts of the selector.
6. Extend certified ray patterns to parameter regions. Resolve their separating
   surfaces and one-sided winner sets, then order events along each ray.
   Finally determine joins to I=1, I_*(S), and C(S,I), restoring feature-swap
   labels and penalty scaling for I>1. Exceptional fibers and the independent
   end-to-end audit feed directly into Milestone 7.

These are distinct gates. Finishing the anchor command is an important audit
and performance milestone, not completion of all Milestone 6 obligations.
