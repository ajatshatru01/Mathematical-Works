# Phase 2 Report — Certified Fixed-Parameter Global Solver (Tasks 2.1–2.4)

Date: 2026-11-28. Status: `EXACT_COMPUTATIONAL_CERTIFICATE` across all verified fixed rational and algebraic parameter triples; parameter-space Phase 3 classification across continuous `(S, I, lam)` regions remains open.

## Summary of Deliverables

1. **Task 2.1 — Independent Truncated-Power Loss Identity** ([algebraic/unified_loss.py](../algebraic/unified_loss.py), [experiments/verify_task21_truncated_power.py](../experiments/verify_task21_truncated_power.py)):
   - Verified `M(a, z, b) = S^2 T_2(b) + (S q / (3 a))[T_3(b + a) - T_3(b)] + (S q / (3 z))[T_3(b + z) - T_3(b)] + (q^2 / (12 a z))[T_4(b + a + z) - T_4(b + a) - T_4(b + z) + T_4(b)]` and `F_S(a, z, b) = q/3 + M - d_a M` symbolically across all 12 active chambers (`++++`, `-+++`, `++-+`, `-+-+`, `--++`, `-++-`, `---+`, `--+-`, `+++-`, `-+--`, `+-+-`, `----`), both interference signs, single-corner and coincident-corner interfaces, and all axis limits (`z -> 0+-`, `a -> 0+`, `(a, z) -> (0, 0)`).

2. **Task 2.2 & 2.4 — Certified Global Stationary-System Solver & Exact Comparison** ([solver/certified_global.py](../solver/certified_global.py), [solver/algebraic_core.py](../solver/algebraic_core.py), [algebraic/exact_elim.py](../algebraic/exact_elim.py), [experiments/check_global_certificate.py](../experiments/check_global_certificate.py)):
   - Accepts exact rational and real algebraic inputs `(S, I, lam)` via `ExactAlgebraicEnv` (including primitive-element fast-path when inputs lie in a single `CRootOf` field).
   - Exploits Theorem T11 (`lam >= min(1, I)*v`), `I > 1` swap duality (`L(I, lam) = I L(1/I, lam/I)`), compact bounds B1 (`U_a, U_c, T_max`), cancellation-free completed-square small-`t` rescaled blow-up certification `_certify_small_t_tail`, Minkowski lower bounds (with exact `((1 - alpha)^2 + t^2)*v` evaluation inside `++++`), 4D interval Taylor/Krawczyk isolation, and factored FLINT resultant elimination fallback for singular/interface/seam boxes.
   - Compares all candidate critical objective values against `min(1, I)*v(S)` using adaptive Arb refinement plus exact resultant minimal-polynomial equality testing (`EXACT_EXPR_SIGN`, `CERTIFIED_ARB_*_DPS`, `EXACT_ALGEBRAIC_EQUALITY_UNIQUE_ZERO`), distinguishing all five Task 2.4 states: `AXIS_ONLY_OPTIMAL`, `NON_AXIS_OPTIMAL`, `AXIS_NON_AXIS_COEXISTENCE`, `MULTI_PHASE_NON_AXIS_COEXISTENCE`, and fail-closed `UNRESOLVED`.

3. **Task 2.3 — Algebraic Degeneracies & Precision Fixes**:
   - Repaired pre-existing sign error `b_star = (1 - alpha + z)*mu` -> `(1 - alpha - z)*mu` for `z < 0` in `_small_t_tail_polynomials`, `_generate_local_witness`, `_G_lower_point`, `_enclose_bias_neg`, `_enclose_biases_pos`, and `_eval_L_taylor`.
   - Replaced `arb ** int` on zero-midpoint balls with binary exponentiation `_arb_pow_int` and exact interval squaring `_arb_sq` to avoid FLINT Arb midpoint-zero `nan` results.
   - Fixed global `flint.ctx.dps` mutation leaks, factored `pb1`/`pb2` before bivariate elimination (`dead_boundaries` stripping without `Q1 == 0` collapse), multi-root `b_cands` disambiguation (`b_ref_bounds`) in `_refine_alg_sym_loss` + lazy `_alg_sym_minpoly_qq`, vanishing leading coefficients `lc_t_exprs`, `---+` double-root closed form, `----` flat dead-bias handling, chamber-interface deduplication, `_analyze_pos_dim_curve` `.is_zero` property fix, and tricritical `c3 == 0, c4_red > 0` tail certification.

## Verified Phase 2 Suite Outputs (`experiments/test_phase2_solver.py`)

Command: `.venv\Scripts\python.exe -u research\mais-o51-smallest-superposition-model\experiments\test_phase2_solver.py` -> exit code `0` (`ALL PHASE 2 CHECKS PASSED`):

| Test instance | Parameters `(S, I, lam)` | Certified status | Runtime | Minimizers | Artifact & Replay |
|---|---|---|---|---|---|
| T11 axis bound | `(1/2, 1, 1/5)` | `AXIS_ONLY_OPTIMAL` | `0.00s` | 4 axis | Replay `verified: True` |
| Axis below `I*v` | `(1/2, 1, 1/20)` | `AXIS_ONLY_OPTIMAL` | `4.22s` | 4 axis | Replay `verified: True` |
| Local bifurcation boundary | `(1/2, 1, lam_loc*)` | `AXIS_ONLY_OPTIMAL` | `103.81s` | 4 axis | Replay `verified: True` |
| Target triple (`S-II*`) | `(1/2, 1, 1/100)` | `NON_AXIS_OPTIMAL` | `31.58s` | 2 symmetric | [global-half-1-001.json](../certificates/global-half-1-001.json) |
| Exact algebraic coexistence | `(3/5, 1, lam_sym)` (deg-7 `CRootOf`) | `AXIS_NON_AXIS_COEXISTENCE` | `116.49s` | 4 axis + 2 sym | [global-coex-3_5-1.json](../certificates/global-coex-3_5-1.json) |
| Asymmetric `S-I` global min | `(1/5, 1, 1/200)` | `NON_AXIS_OPTIMAL` | `99.89s` | 4 asymmetric | [global-asym-1_5-1.json](../certificates/global-asym-1_5-1.json) |
| Swap duality `I > 1` | `(4/5, 5, 1/100)` | `NON_AXIS_OPTIMAL` | `24.16s` | 2 symmetric | [global-duality-4_5-5.json](../certificates/global-duality-4_5-5.json) |
| Algebraic `S` | `(1/sqrt(2), 1/2, 1/50)` | `AXIS_ONLY_OPTIMAL` | `8.87s` | 2 axis | Replay `verified: True` |
| Near `S-II*` / `S-I` transition | `(1/3, 1, 3987/1000000)` | `NON_AXIS_OPTIMAL` | `185.53s` | 4 asymmetric | [global-near-multiphase-1_3-1.json](../certificates/global-near-multiphase-1_3-1.json) |
| Tricritical tail (`c3=0, c4_red>0`) | `(S_tri, 1, lam_loc*)` | Tail cutoff `6.103515625e-05` | — | — | `exact_sign(c3)=0, c4_red=1` |
| IVT multi-phase flip | `(1/3, 1, 3/1000)` -> `(1/3, 1, 5/1000)` | `NON_AXIS_OPTIMAL` (`S-II*` -> `S-I`) | — | 2 sym -> 4 asym | Replay `verified: True` |

Note on `pytest`: `tests/test_optimization.py` passed standalone (`1 passed in 5.54s`) and `pytest --ignore=tests/test_optimization.py -k "not test_lean_build"` passed (`10 passed, 1 deselected in 20.28s`). Running `test_optimization.py` after `test_constraint_solving.py` in the same Windows pytest process triggers a pre-existing `scs` DLL handle exception `0xc0000008`, and `tests/test_lean.py::test_lean_build` is blocked inside sandbox (`PermissionError` on `lake.exe`).
