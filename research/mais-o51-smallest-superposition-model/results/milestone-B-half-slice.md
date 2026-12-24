# Milestone 3.2 (Milestone B) & Task 4.2 — Complete Regularization Slice at $S = 1/2, I = 1, \lambda > 0$

Date: 2026-11-28. Status: `EXACT_COMPUTATIONAL_CERTIFICATE` (plus analytical monotonicity, `T11`, `T14`, `T15`, `T23`, `T24`, `T27` reductions) across the **entire open ray $\lambda \in (0, \infty)$**. Reproduced deterministically by [experiments/verify_half_slice.py](../experiments/verify_half_slice.py) driving [phase_diagram/half_slice_solver.py](../phase_diagram/half_slice_solver.py) (`456.38s`, exit `0`).

## Exact Landmarks ($S = 1/2, I = 1$)

- Moments and axis value: $q = 1/2$, $\mu = 1/4$, $v(1/2) = 5/48$, $U_a = \frac{4+\sqrt{10}}{4-\sqrt{10}} \approx 8.54970355$.
- Local S-I bifurcation threshold (`T17`–`T19`):
  $$\lambda_c\!\left(\frac12, 1\right) = \lambda_{\text{loc}}^*\!\left(\frac12, 1\right) = -\frac{235}{768} + \frac{5\sqrt{10}}{48} \in [0.023414339600872847 \pm 4.5\times 10^{-62}],$$
  with $c_3^* > 0$ and $c_{4,\text{red}} > 0$ (supercritical bifurcation).
- Symmetric S-II\* threshold $\lambda_{\text{sym}}$ where $L_{\text{sym}}(r, b, \lambda) = 5/48$:
  unique root in $(0.02325, 0.02335)$ of the degree-7 minimal polynomial
  $$5261871808512\lambda^7 + 5082489815040\lambda^6 + 1761306523729920\lambda^5 + 2569751097016320\lambda^4 + 332905454184960\lambda^3 - 34731589280688\lambda^2 + 4904338405080\lambda - 100389269075 = 0,$$
  giving $\lambda_{\text{sym}} \in [0.023298259331197357 \pm 4.5\times 10^{-62}]$ and $r_{\text{sym}} \approx 0.6391658418$.
- **Exact S-II\* $\leftrightarrow$ S-I coexistence crossover $\lambda_{\text{tr}} \in (23/1000, \lambda_{\text{sym}})$**:
  $$\lambda_{\text{tr}} \in \left[\frac{4075276919475823118361}{174917688163900000000000},\ \frac{4075276922974176881639}{174917688163900000000000}\right] \subset [0.0232982551 \pm 1.51\times 10^{-11}] < \lambda_{\text{sym}}.$$
  Because $\lambda_{\text{tr}} < \lambda_{\text{sym}} < \lambda_{\text{loc}}^*$, asymmetric **S-I preempts axis disappearance** of symmetric **S-II\*** by $\sim 4.23\times 10^{-9}$ in $\lambda$ before disappearing continuously at $\lambda_{\text{loc}}^*$.

## Certified 5-Part Proof Structure (`C1`–`C5` + Crossover)

1. **`C1` — Infinite Upper Ray $[\lambda_{\text{loc}}^*, \infty)$**:
   Unrestricted global certificate at exact algebraic $\lambda = \lambda_{\text{loc}}^*(1/2, 1)$ ([slice-half-1-lam_loc.json](../certificates/slice-half-1-lam_loc.json), `AXIS_ONLY_OPTIMAL`, replay-verified) combined with `T27` (`R > 0 => L_{\lambda} > L_{\lambda_{\text{loc}}^*} > 5/48`) and `T11` certifies `AXIS_ONLY_OPTIMAL` (4 axis minimizers) for all $\lambda \ge \lambda_{\text{loc}}^*$.
2. **`C2` — Unrestricted Anchor $\lambda_0 = 23/1000$**:
   [slice-half-1-023.json](../certificates/slice-half-1-023.json) certifies `NON_AXIS_OPTIMAL` (2 symmetric `S-II*` minimizers with $t_{\text{II}}(0.023) \approx 0.64169386$, replay-verified). By `T27`, all global minimizers satisfy $t \ge t_{\text{II}}(0.023) > 0.638$ for $\lambda \le 0.023$, and $t \le t_{\text{II}}(0.023) < 0.645$ for $\lambda \ge 0.023$.
3. **`C3` — Fixed-Interference Envelope $H_{1/2,1}(t)$ on $[0.638, U_a]$ (Task 4.2)**:
   - On $[0.638, 0.945]$ (`256` cells): $b^*(t)$ stays strictly in interior `++-+`, and $\lambda_{\text{sym}}(t) = -\frac{H_{\text{sym}}'(t)}{4t}$ is strictly decreasing (`dlam_sym/dt <= -0.0101 < 0`) from $> 0.02343$ to $< -0.00031$.
   - On $[0.945, U_a]$ (`579` cells): $H_{\text{sym}}'(t) \ge 1.22\times 10^{-5} > 0$ strictly (crossing $b^* = 0$ near $t \approx 1.25$ via $C^1$ hull).
   - On $[0.638, 1.58]$ (`3270` convexity cells, `5250` outer $\sigma=-1$ cells, `624` $\sigma=+1$ cells): $H_{1/2,1}(t) = H_{\text{sym}}(t)$ is uniquely attained on the symmetric manifold $a = c = t, \sigma = -1$. On $[1.58, U_a]$ (`1300` + `275` cells), $E_0 > 5/48$ strictly for both signs.
   - Combined with `C2`, **symmetric `S-II*` (2 minimizers) is uniquely optimal on all $\lambda \in (0, 23/1000]$**.
4. **`C4` — $\lambda$-Free Middle-$t$ Exclusion $[0.025, 0.638]$**:
   Certifies $E_0(a, t^2/a, \sigma t, b_1, b_2) + 2\lambda_{\text{sym}} t^2 > 5/48$ across all $t \in [0.025, 0.638]$ and both $\sigma \in \{-1, +1\}$ (`3235 + 2871` cells in $\sigma=-1$, `3536 + 88` cells in $\sigma=+1$). For $\lambda \ge \lambda_{\text{sym}}$, $L_\lambda > 5/48$; for $\lambda < \lambda_{\text{sym}}$, comparison with $t_* \approx 0.63917 > 0.638$ gives $L_\lambda - L_\lambda(x_*) = (L_{\lambda_{\text{sym}}} - v) + 2(\lambda_{\text{sym}} - \lambda)(t_*^2 - t^2) > 0$. Thus $[0.025, 0.638]$ is globally suboptimal for **all $\lambda > 0$**.
5. **`C5` — Rescaled Small-$t$ Continuation & Uniqueness on $0 < t \le 0.025$**:
   `T07` localizes $E_0 \le v$ to $|a-1|/t \le 2.35$ ($a \in [0.959, 1.058]$, $c \le 0.00066$); `T14` + `T15` analytically exclude $\sigma = +1$ and dual-`++++` ($b_1 \ge t$); `T10` excludes `-+--`; completed-square + centered gradient subdivision eliminates `-+-+` (`33` cells) and outer `++-+` (`1071` cells); across 32 subintervals covering $t \in [0, 0.025]$, $D_\kappa \times D_\theta = [0.20, 0.28] \times [0.06, 0.11]$ has $\det H_{(\kappa,\theta)} \ge 0.2179 > 0$, strictly contracting 2D Krawczyk boxes, and $\frac{d\lambda_{\text{SI}}}{dt} \le -0.01629 < 0$, mapping diffeomorphically onto $[\lambda_{\text{SI}}(0.025), \lambda_{\text{loc}}^*]$ with $\lambda_{\text{SI}}(0.025) \approx 0.02297226 < 23/1000$.
6. **Unique Crossover $\lambda_{\text{tr}}$**:
   Across $[\lambda_{\text{tr}}^-, \lambda_{\text{tr}}^+]$, $L_{\text{sym}} - L_{\text{SI}}$ crosses from $< 0$ to $> 0$ (`+/- 8.17e-12`) with certified slope $2(t_{\text{II}}^2 - t_{\text{I}}^2) \ge 0.8169 > 0$.

## Complete Phase Sequence Summary ($S = 1/2, I = 1$)

| $\lambda$ interval | Certified Status | Globally Optimal Phase & Symmetry | Minimizer Count |
|---|---|---|---|
| $(0, \lambda_{\text{tr}})$ | `NON_AXIS_OPTIMAL` | Symmetric `S-II*` in `(++-+ , ++-+)`, $r(\lambda)$ decreasing $0.9390 \to 0.63917$ | 2 |
| $\lambda = \lambda_{\text{tr}}$ | `MULTI_PHASE_NON_AXIS_COEXISTENCE` | Coexistence of `S-II*` (2) and asymmetric `S-I` (4), $L_{\text{tr}} \approx 0.1041666632$ | 6 |
| $(\lambda_{\text{tr}}, \lambda_{\text{loc}}^*)$ | `NON_AXIS_OPTIMAL` | Asymmetric `S-I` in `(++-+ , ++++)`, continuous $t_{\text{SI}}(\lambda) \to 0^+$ | 4 |
| $[\lambda_{\text{loc}}^*, \infty)$ | `AXIS_ONLY_OPTIMAL` | Continuous disappearance at $\lambda_c = \lambda_{\text{loc}}^*$; both axes only | 4 |

Artifact: [certificates/milestone-B-half-slice.json](../certificates/milestone-B-half-slice.json).
