# Failed approaches and corrected assumptions

1. **Naive antiderivative formula for square integral (`exact_objective.py` v1)**
   - *Approach*: Evaluated $\int_0^1 x(\alpha x + s)_+^2 dx$ via $\frac{(\alpha+s)_+^4 - s_+^4}{4\alpha^2}$ and subtracted shifted antiderivatives divided by $\beta$.
   - *Stopping condition / Obstruction*: Catastrophic float64 cancellation when $|\beta| \sim 10^{-5}$ or $\alpha \sim 10^{-8}$ produced spurious negative objective values (`-570.5`, `-5.9e7`).
   - *Artifact*: Replaced in `experiments/exact_objective.py` by Sutherland-Hodgman polygon clipping + exact 3-edge-midpoint triangle quadrature (nonnegative terms, zero division by $\alpha, \beta$, `< 2e-17` error vs SymPy).
   - *Lesson*: Never evaluate piecewise-polynomial expectations via divided differences of higher-degree powers near degenerate parameter boundaries in floating point.

2. **Conjecture that $I = 1$ implies equal-magnitude global minimizers $|w_1| = |w_2|$**
   - *Assumptions tested*: Tested whether $w_2 = -w_1$ is optimal across $I = 1, S \in (0,1), \lambda \ge 0$.
   - *Obstruction*: Explicitly falsified in three distinct regimes: (i) at $\lambda = 0$ for $S < S_2 \approx 0.2936$ (exact certificate at $S=1/5, I=1, \lambda=0$ beats best symmetric `0.10620` with `0.105516`); (ii) near $\lambda_c$ for $S \in (S_{\text{sym-0}}, S_A)$ where symmetric `S-II*` yields to asymmetric `S-I`; (iii) near $\lambda_c$ for $S > S_B \approx 0.7634$ where symmetric `S-II*` buckles into asymmetric `S-III` (`exact_phase_certificates.py` witness 6 at $S=4/5, I=1, \lambda=3753/100000$).
   - *Lesson*: Feature-importance symmetry $I = 1$ does not enforce weight-magnitude symmetry because the ReLU kink and quartic penalty $2\lambda w_1^2 w_2^2$ induce spontaneous symmetry breaking.

3. **Conjecture that fixed-$(a, b_1) = (1, t\mu)$ perturbation gives the true local axis instability threshold**
   - *Assumptions tested*: Tested whether $2\lambda \le I v - C$ from `results/partial-solution.md` is the exact local bifurcation surface of the axis $(1, 0)$.
   - *Obstruction*: Falsified because optimizing $a = 1 + \kappa \zeta$ and $b_1 = \theta \zeta$ strictly lowers the quadratic coefficient from $C = C(\mu)$ to $C_{\text{true}}(S) < C(\mu)$ via $\kappa_* = \frac{3}{4}(q - 2\theta_*)$ and $\theta_* < \mu$, strictly raising the threshold to $\lambda_{\text{loc}}^*(S, I) = \frac{I v - C_{\text{true}}}{2}$ and reversing the cubic coefficient $c_3$ from negative to positive for all $S > S_{\text{tri}} \approx 0.133555$.
   - *Lesson*: Perturbation bounds with frozen nuisance parameters ($w_1=1, b_1=t\mu$) give sufficient instability criteria but miss the true bifurcation threshold and criticality order.

4. **Conjecture that same-sign weights ($w_1 w_2 > 0$) never beat the axis optimum $\min(1, I) v$**
   - *Assumptions tested*: Tested $\inf_{w_1,w_2>0} L_{S,I,0} \ge \min(1,I) v$.
   - *Obstruction*: Falsified across many $(S, I)$ pairs near $I = 1$ (e.g. $S = 0.7, I = 1.0, \lambda = 0$ achieves `0.07537 < 0.07750 = v` with negative $b_1 \approx -0.145$). However, same-sign configurations were always strictly beaten by opposite-sign ($z < 0$) configurations (`0.02931`).
   - *Lesson*: Excluding $z > 0$ requires comparing against $z < 0$ (via $\Phi_S(\alpha, -\beta) \le \Phi_S(\alpha, +\beta)$), not against the coordinate axes.

5. **Simple explicit shift witnesses $b_- = b_+ + \beta$ and $b_- = \max(0, b_+ + \beta q)$ for L5**
   - *Obstruction*: $b_+ + \beta$ incurs excessive $(0,0)$-atom penalty $S^2 (b_+ + \beta)_+^2$ when $b_+ > -\beta$; $\max(0, b_+ + \beta q)$ fails when $\alpha > 1$ requires negative bias. The un-clamped mean-matching shift $b_- = b_+ + \beta q$ succeeds across all tested $\Phi_S(\alpha, +\beta) < v$ points and admits a clean Peano stop-loss proof for $b_+ - S\beta \ge -\alpha$.
   - *Lesson*: Moment-matching ($b_- = b_+ + 2\beta\mu$) aligns quadratic terms identically and isolates the skewness advantage of ReLU clipping.

6. **Unbounded Nelder-Mead polishing inside sign-constrained searches (`explore_phases.py` v1)**
   - *Obstruction*: Unbounded Nelder-Mead crossed $w_2 = 0$ from $w_2 > 0$ into $w_2 < 0$, causing false positive `z > 0` alerts. Fixed in `analyze_branches.py` using penalty-bounded Nelder-Mead.
