# Lemma dependency graph

Superseding update (2026-11-27): M-ppmp and the sparse-limit convergence obligation are now `verified` by `results/scalar-reduction-theorems.md`. The corrected L5b proof is in `results/corrected-peano-identity.md`. The full L6b implication and global phase diagram remain `unverified`; see STATUS.md. The graph below records the earlier dependency structure and is retained as history, not the current completion claim.

```mermaid
graph TD
  L1[L1: Moments and symmetries - VERIFIED] --> L2[L2: Variable reduction and bias decoupling - VERIFIED]
  L1 --> L4[L4: Axis optimum and bias uniqueness - VERIFIED]
  L2 --> L3[L3: Coercivity and global existence - VERIFIED]
  L2 --> L5a[L5a: ++++ exclusion and dead-X bound - VERIFIED]
  L2 --> L5b[L5b: Peano dominance for smid >= -a^2/(a+1) & -+-+ - VERIFIED]
  L2 --> L5c[L5c: Residual -+++ sliver smid < -a^2/(a+1) - UNVERIFIED]
  L2 --> L6a[L6a: Closed-form chambers and bias positivity alpha<=1 - VERIFIED]
  L6a --> L6b1[L6b-analytic: -+--, -+-+, ++--, ++++ uniq, ++-+ a>=1, cond. reduction - VERIFIED]
  L6b1 --> L6b[L6b: Residual ++-+ d_beta F >= 0 for alpha<1 - UNVERIFIED]
  L6a --> L7[L7: Optimized local S-I series, C_true, S_tri - VERIFIED]
  L6a --> L8[L8: Exact S-II*, S-III quadratic bias, q->0 scaling - VERIFIED]
  L4 --> L9[L9: Exact rational phase certificates - VERIFIED]
  L7 --> L9
  L8 --> L9
  L3 --> T[Phase diagram synthesis - MIXED]
  L5a --> T
  L5b --> T
  L5c --> T
  L6b --> T
  L9 --> T
```

## Lemma status summary

| ID | Statement | Status | Evidence / Method |
|---|---|---|---|
| **L1** | $\mu = q/2$, $v = q/3 - q^2/4 = qS/3 + q^2/12$; sign-flip invariance; swap duality $(S, I, \lambda) \leftrightarrow (S, 1/I, \lambda/I)$. | `verified` | Elementary algebra; Lean 4 formalization in `formal/MaisO51.lean`. |
| **L2** | $L(w_1,w_2,b_1,b_2) = F_S(w_1^2, w_1 w_2, b_1) + I F_S(w_2^2, w_1 w_2, b_2) + 2\lambda w_1^2 w_2^2$. | `verified` | Exact algebraic identity; SymPy check to $< 3 \times 10^{-17}$ in `experiments/exact_objective.py`. |
| **L3** | For all $S \in (0,1), I>0, \lambda>0$, $L$ is coercive on sublevel sets $\{L \le \min(1,I)v\}$ (up to inactive bias equivalence) and attains its global minimum. | `verified` | Analytical proof via $g(a, u) \ge \frac{1}{3}(\frac{a-1}{a+1})^2$ and $L^2$ triangle inequality as $c \to 0$. |
| **L4** | On $w_1 w_2 = 0$, $\min L = \min(1,I) v$, uniquely attained (up to sign) at $(\pm 1, 0, 0, \mu)$ ($I \le 1$) and $(0, \pm 1, \mu, 0)$ ($I \ge 1$). | `verified` | Proof in `results/partial-solution.md` + uniqueness check of $b_1=0$. |
| **L5a** | Both coordinates in `++++` gives $L > \min(1,I)v$; dead-$X$ edge ($b_+ \le -\alpha, \alpha,\beta>0$) gives $F_S(\alpha,+\beta,b_+) > v$. | `verified` | Exact polynomial lower bound & completing the square in $\beta$. |
| **L5b** | For $\alpha,\beta > 0$, odd-kernel Peano identity $\Delta(b_+) = \beta \int_{-\infty}^0 g(\frac{s-b_+}{\beta})\phi''(s)\,ds$ gives strict dominance for all $b_+ + \beta\mu \ge -\frac{\alpha^2}{\alpha+1}$, and inflection/monotonicity completely closes **L5c** chamber `-+-+` ($b_+^* + \beta \le 0$). | `verified` | Analytical odd-kernel proof, SymPy verification (`verify_l5c_l6b_lemmas.py`), and Lean 4 (`stop_loss_core`, `l5c_mpmp_ap_le1_mono`). |
| **L5c** | Residual `-+++` corner sliver where $b_+^* \in (-\beta, 0) \cap (-\alpha, 0)$, $\Phi_S(\alpha,+\beta) < v$, and $b_+^* + \beta\mu < -\frac{\alpha^2}{\alpha+1}$ ($\max q \approx 0.140$). | `unverified` (analytically) | Subtracting $C=2$ gives numerical ratio $\text{pos\_lb}/\text{neg\_ub} \ge 146.5$ across 50,000 samples (0 violations) plus 3,000 random samples in `adversarial_sign_test.py`. |
| **L6a** | Exact closed-form formulas for all 6 negative-$\beta$ chambers; universal bias positivity $b^*(\alpha, -\beta) > 0$ for $\alpha \in (0, 1], \beta > 0$. | `verified` | SymPy exact integration + derivative positivity proof at $b=0$ and pointwise monotonicity for $b < 0$. |
| **L6b** | Chambers `-+--` and `-+-+` excluded; `++++` unique bias when $(1-\alpha+\beta)\mu \ge \beta$; $\partial_\beta F_{++--} > 0$; $\partial_\beta F_{++-+}|_b - \mu \partial_u F_{++-+} > 0$ ($\alpha \ge 1$); and full conditional reduction of L6b (`S-I, S-II, S-III`, $b_i>0$, $a \ge c$) to the sole residual condition $\partial_\beta F_{++-+}(\alpha, -\beta, b^*) \ge 0$ for $0 < \alpha < 1$ (`M-ppmp`). | `mixed` (`verified` modulo `M-ppmp` for $0 < \alpha < 1$) | Symbolic & Lean 4 certificates (`mpmm_*`, `mpmp_*`, `ppmm_*`, `ppmp_ap_ge1_offshell`, `ppmm_gap_lower_bound`) + `verify_l5c_l6b_lemmas.py`; residual `M-ppmp` ($\alpha < 1$) verified numerically across 30,000+ samples (`RHS/LHS <= 0.6865`, 0 counterexamples). |
| **L7** | Exact optimized local expansion around $(1,0)$: $\kappa_*(\theta) = \frac{3}{4}(q-2\theta)$, $\theta_*(S)$, closed-form $\lambda_{\text{loc}}^*(S,I) = \frac{I v - C_{\text{true}}(S)}{2}$, tricritical point $S_{\text{tri}} \approx 0.133555$ ($144 S^6 - 360 S^5 + 129 S^4 - 12 S^3 - 26 S^2 - 4 S + 1 = 0$). | `verified` | Exact SymPy series & resultant factorization (`exact_perturbation_and_symmetric.py`, `analyze_chambers_kkt.py`). |
| **L8** | Exact algebraic system for `S-II*`, quadratic formula for $b_2^*(c,\zeta)$ in `S-III`, and sparse limit $\lim_{S\to 1^-} \frac{\lambda_c(S,I)}{1-S} = \frac{\min(1,I)}{3}$. | `verified` (algebraic systems); `unverified` (rigorous convergence bound of $\lambda_c/(1-S)$) | Exact SymPy derivation (`exact_phase_equations.py`) + asymptotic derivation and numerical check down to $q = 0.01$. |
| **L9** | Six exact SymPy rational certificates realizing `S-I`, subcritical `S-I`, `S-II*` survival above $\lambda_{\text{loc}}^*$, asymmetric `S-II`, `S-III` below $\lambda_{\text{loc}}^* = 0$, and buckled `S-III` above $\lambda_{\text{sym}}$ at $I=1$. | `verified` | Exact SymPy rational arithmetic in `experiments/exact_phase_certificates.py`. |
