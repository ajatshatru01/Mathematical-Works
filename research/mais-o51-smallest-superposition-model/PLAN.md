# Research plan

## Current continuation priorities (2026-11-27)

1. Use `results/scalar-reduction-theorems.md` as the proved base: M-ppmp and the sparse limit are closed; lambda_c<=min(1,I)v holds without sign exclusions.
2. Finish L5c-rem analytically, using the corrected first-stop-loss identity or the three-variable stationary-scale elimination in `experiments/search_residual_normalized.py`. Do not promote solver timeouts or uncertified unsat reports to proofs.
3. Either finish every implication of the simplified negative-sign chamber reduction, or use the exhaustive 72-system generator in `experiments/algebraic_candidates.py` directly.
4. Implement certified feasible real-root isolation and objective comparisons, preserving special fibers, positive-dimensional critical sets, all activation interfaces and ties. This is the principal outstanding global classification task.
5. Use `results/corrected-local-bifurcation.md` for local coefficients; the old I-independent tricritical interpretation is superseded. Global competition can preempt a local branch.

The historical plan below is retained for provenance.

## Baselines and examples

- Axis baselines: $(w_1, w_2) = (1, 0)$ (loss $I v$) and $(0, 1)$ (loss $v$), plus $(0, 0)$ (loss $(1+I)v$). Already proved in `results/partial-solution.md`; re-verify independently and check uniqueness of bias.
- Local perturbation around $(1, 0)$: $w_1 = 1, w_2 = -t$ ($t > 0$ small) gives cubic instability for $2\lambda \le I v - C$ when $I \le 1$.
- Construct exact rational witnesses in each discovered phase.

## Proof strategies

1. **Variable reduction & decoupling**: Parameterize $a = w_1^2 \ge 0$, $c = w_2^2 \ge 0$, $z = w_1 w_2 = \sigma \sqrt{ac}$ ($\sigma \in \{+1, -1\}$). Reduce $L(w_1, w_2, b_1, b_2)$ to $\Phi_S(a, z) + I \Phi_S(c, z) + 2\lambda a c$, where $\Phi_S(\alpha, \beta) = \inf_{b \in \mathbb{R}} F_S(\alpha, \beta, b)$.
2. **Coercivity & existence**: Prove $L$ attains its infimum on $\mathbb{R}^4$ for all $S \in (0,1), I > 0, \lambda > 0$ by ruling out escaping sequences ($a \to \infty, c \to 0$ with $ac$ bounded; $a \to \infty$ or $c \to \infty$; $b_i \to \pm \infty$).
3. **Sign elimination**: Determine whether $z > 0$ (same-sign weights) can ever beat the axis optimum $\min(1, I) v$.
4. **Activation chamber classification**: For $z \le 0$ (and $z > 0$), partition $(a, z, b)$ by the four corner thresholds $b \in \{0, -a, -z, -(a+z)\}$, solve $b^*(\alpha, \beta)$ analytically on each chamber, and eliminate suboptimal chambers.
5. **Global minimization over $(a, c)$**: Solve KKT / stationarity equations and compare interior candidates, boundary candidates, and axes across $(S, I, \lambda)$ to obtain the exact phase diagram and disappearance threshold $\lambda_c(S, I)$.

## Counterexample strategies

- Attack every reduction hypothesis (e.g., whether $b \mapsto F_S(\alpha, \beta, b)$ can have multiple local minima; whether $z > 0$ can beat axes for small $S$ or asymmetric $I$; whether $w_1^2 > 1$ or unequal magnitudes $|w_1| \neq |w_2|$ occur at $I = 1$; whether global disappearance of superposition happens via second-order pitchfork/cubic instability or first-order jump!).
- Test degenerate limits $S \to 0^+$, $S \to 1^-$, $I \to 0^+$, $I \to \infty$, $\lambda \to 0^+$.

## Computational experiments

- `exact_objective.py`: exact piecewise-polynomial evaluator verified against SymPy ($< 10^{-16}$ error).
- `explore_phases.py`: check unimodality of $F_S(\alpha, \beta, \cdot)$ and multi-start global optimization across $(S, I, \lambda)$ grid to map candidate regimes and test for first-order vs second-order transitions.
- Exact symbolic/algebraic curve solvers and rational witnesses for every phase boundary.

## Formalization plan

- Keep all problem-specific work strictly inside `research/mais-o51-smallest-superposition-model/` (store formalization notes, Lean sketches/source-to-formal correspondence under `research/mais-o51-smallest-superposition-model/formal/`). Do not modify repository-wide `formal/` or `memory/` files unless explicitly requested.

## Stop conditions and resource bounds

- Keep grid sweeps bounded to seconds/minutes; verify any numerical discovery symbolically or algebraically before promoting beyond `unverified`.
- Record any falsified conjecture (e.g. "only $w_2 = -w_1$ occurs at $I=1$" or "second-order transition everywhere") in `FAILED_APPROACHES.md` and `memory/failed_attempts.jsonl`.
