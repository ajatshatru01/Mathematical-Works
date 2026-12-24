# The smallest superposition model — MAIS-O51

Problem ID: `mais-o51-smallest-superposition-model`  
Created: 2026-11-27T04:26:17+05:30

## Original problem statement

Source: [MAIS-O51](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md) ("The regularized phase diagram of the smallest model", status: open; accessed 2026-11-27).

> Let $X, Y$ be independent with distribution $S \delta_0 + (1 - S) \operatorname{Uniform}[0, 1]$, $0 < S < 1$.
> For $I, \lambda > 0$, minimize over real $w_1, w_2, b_1, b_2$:
> $$\mathbb{E}\big[(X - \operatorname{ReLU}(w_1^2 X + w_1 w_2 Y + b_1))^2 + I (Y - \operatorname{ReLU}(w_1 w_2 X + w_2^2 Y + b_2))^2\big] + 2\lambda w_1^2 w_2^2.$$
> The target is the complete global minimizer phase diagram and disappearance threshold for superposition.

## Formalized statement

Let $S \in (0, 1)$, $q := 1 - S \in (0, 1)$, $I > 0$, and $\lambda > 0$ (with $\lambda = 0$ tracked as the unregularized baseline). Let $X, Y$ be independent random variables on a probability space with common law $\mu_S = S \delta_0 + (1-S) \operatorname{Unif}[0,1]$. Define $\operatorname{ReLU}(u) := \max(u, 0)$ for $u \in \mathbb{R}$, and define the objective $L_{S,I,\lambda} : \mathbb{R}^4 \to [0, \infty)$ by
$$L_{S,I,\lambda}(w_1, w_2, b_1, b_2) := \mathbb{E}\big[(X - \operatorname{ReLU}(w_1^2 X + w_1 w_2 Y + b_1))^2\big] + I \, \mathbb{E}\big[(Y - \operatorname{ReLU}(w_1 w_2 X + w_2^2 Y + b_2))^2\big] + 2\lambda w_1^2 w_2^2.$$

Tasks:
1. Determine existence of global minimizers $(w_1, w_2, b_1, b_2) \in \mathbb{R}^4$ for all $(S, I, \lambda) \in (0,1) \times (0,\infty)^2$.
2. Classify all global minimizers (up to the exact sign symmetry $(w_1, w_2) \mapsto (-w_1, -w_2)$, and noting non-uniqueness of inactive biases if a weight vanishes) across the entire parameter space $(S, I, \lambda) \in (0,1) \times (0,\infty)^2$.
3. Define superposition precisely as the regime where no global minimizer lies on the coordinate axes $\{w_1 w_2 = 0\}$, and determine the exact disappearance threshold $\lambda_c(S, I)$ (and all internal phase boundaries within the superposition and axis regimes).

## Conventions and edge cases

- Moments of $X$: $\mu := \mathbb{E}[X] = q/2$, $\mathbb{E}[X^2] = q/3$, $v := \operatorname{Var}(X) = q/3 - q^2/4 = \frac{q(4-3q)}{12} > 0$.
- Symmetries:
  1. Global sign flip $(w_1, w_2, b_1, b_2) \mapsto (-w_1, -w_2, b_1, b_2)$ preserves $L_{S,I,\lambda}$.
  2. Feature swap: $L_{S,I,\lambda}(w_1, w_2, b_1, b_2) = I \cdot L_{S, 1/I, \lambda/I}(w_2, w_1, b_2, b_1)$.
- Edge cases:
  - Axis points $w_1 = 0$ or $w_2 = 0$ ($w_1 w_2 = 0$): no regularization penalty; optimal axis configurations have $b_i = \mu > 0$ on the dropped coordinate, except $(0, 0)$ where $L = (1+I)v > \min(1, I)v$.
  - $w_1 \neq 0, w_2 = 0$ vs $w_1 = 0, w_2 \neq 0$, especially at $I = 1$.
  - Escaping sequences ($|w_1| \to \infty$ with $w_2 \to 0$ keeping $w_1 w_2$ bounded; $b_i \to \pm \infty$).
  - Limiting regimes $S \to 0^+$, $S \to 1^-$, $I \to 0^+$, $I \to \infty$, $\lambda \to 0^+$.

## Claim status

`unverified` (partial results for axis optimum, local cubic perturbation, and one rational witness exist in `results/partial-solution.md`).

## Acceptance criteria

- Rigorous proof of coercivity / existence of global minimizers.
- Exhaustive exact classification of all candidate global minimizers across activation regimes and boundaries.
- Closed-form or algebraic-implicit characterization of all phase boundaries and the superposition disappearance threshold $\lambda_c(S, I)$, verified symbolically (SymPy) and/or formally (Lean 4) where applicable, with independently checkable exact witnesses.
