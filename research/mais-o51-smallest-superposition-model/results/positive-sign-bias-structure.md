# Task 1.3 / P0 #4 — Positive-Sign Bias Structure $\Phi_S(\alpha, +\beta)$

Date: 2026-11-28. Status: `ANALYTICALLY_PROVED` (elementary SOS identities, interface calculus, and third-derivative convexity) + `EXACT_COMPUTATIONAL_CERTIFICATE` for disproof witnesses via [experiments/certify_positive_bias_structure.py](../experiments/certify_positive_bias_structure.py).

## Main Theorems

Let $S \in (0, 1)$, $q = 1 - S$, $v(S) = q/3 - q^2/4$, $\alpha > 0$, and $\beta > 0$. Consider $b \mapsto g(b) := F_S(\alpha, +\beta, b)$ across all six positive-interference chambers (`----`, `---+`, `--++`, `-+-+`, `-+++`, `++++`).

### 1. Unrestricted Global Bias Uniqueness Fails (`DISPROVED`)

Unlike negative interference ($\sigma = -1$, `T24`), unrestricted optimization of $b \mapsto F_S(\alpha, +\beta, b)$ over $b \in \mathbb{R}$ **does not** have a unique local minimum or a unique global minimizer:

1. **Coexisting strict local minima (Witness A)**: at $(S, \alpha, \beta) = (7/10, 3/5, 1)$, $g$ has two strict local minima: `--++` at $b \approx -0.644027$ ($\partial_b^2 F \approx +0.17758$, $F \approx 0.086779$) and `-+++` at $b \approx -0.246589$ ($\partial_b^2 F \approx +0.43181$, $F \approx 0.078787$), separated by a `-+++` local maximum at $b \approx -0.582180$ ($\partial_b^2 F \approx -0.44683$).
2. **Lower-chamber `--++` global victory (Witness B)**: at $(16/25, 1/160, 7/10)$, the global minimizer lies strictly in `--++` ($b \approx -0.338118$, $F \approx 0.115797$), strictly beating the unique convex upper-chamber `++++` minimum ($b \approx +0.052875$, $F \approx 0.129432$).
3. **Exact algebraic double-global-minimum tie (Witness C)**: at $S = 7/10, \beta = 7/10$, let $\alpha_{\text{tie}} \approx 0.1443625589$ be the second real root (`real_arbs[1]`) of the irreducible degree-6 polynomial
   $$5140000\alpha^6 - 94638000\alpha^5 + 834280000\alpha^4 - 2147641020\alpha^3 + 1879915260\alpha^2 - 375362260\alpha + 21114709 = 0.$$
   At $(7/10, \alpha_{\text{tie}}, 7/10)$, `--++` ($b_{\text{--++}} \approx -0.36366147$, $\partial_b^2 F > 0$) and `++++` ($b_{\text{++++}} \approx +0.02334562$, $\partial_b^2 F = 2$) attain the **exact equal global minimum** $F_{\min} \approx 0.09471395 > v(7/10) = 0.0775$ (proved algebraically via vanishing pseudo-remainder modulo the degree-6 minimal polynomial and separated from the intermediate `-+++` local maximum). Rational bracketing points $\alpha = 144/1000$ and $\alpha = 145/1000$ flip the global winner from `--++` to `++++`.
4. **Interior `---+` global minimum (Witness D)**: at $(1/2, 5, 3)$, $b^* = -11/2$ lies strictly inside `---+` with $F = 167/1152 > 5/48$.

### 2. Complete Classification & Global Sublevel Uniqueness (`T37`, `T38`)

Despite unrestricted non-uniqueness, exact structural regularity completely classifies the positive-$\beta$ landscape:

1. **Global $C^1$ regularity and interface jumps**: $g$ is $C^1(\mathbb{R})$, $C^2$ across $-( \alpha + \beta )$ (`---- | ---+`), $-\beta$ (`---+ | --++` and `-+-+ | -+++`), and has exact curvature jumps $\Delta g''(-\alpha) = -2Sq/\alpha < 0$ and $\Delta g''(0) = 2S^2 > 0$.
2. **Strict lower-region sublevel barrier ($\{ \alpha + b \le 0 \}$)**: For **all** $S \in (0, 1), \alpha > 0, \beta > 0$, and $b \le -\alpha$ (chambers `----`, `---+`, `--++`),
   $$F_S(\alpha, +\beta, b) > v(S).$$
   Specifically:
   - On `----`: $F - v = q^2/4 > 0$.
   - On `---+`, with $x = -(\alpha+b) \ge 0$, $y = -(\beta+b) \ge 0$, $z = \alpha+\beta+b \ge 0$:
     $$\frac{12\alpha^2\beta(F - v)}{q} = 3x(y+z)^2 + 3y^2z + yz^2\big((z-2)^2 + 2\big) + z^3\!\left(\left(z - \frac{3}{2}\right)^2 + \frac{3}{4}\right) > 0.$$
   - On `--++`, with $u = \beta+b \ge 0$, $w = -(\alpha+b) \ge 0$:
     $$\frac{12\beta(F - v)}{q} = 3qw + 4u^3 + q\,Q(\alpha, u), \qquad \partial_\alpha Q = 3\!\left(\alpha + \frac{4u-3}{3}\right)^2 + \frac{2}{3}u^2 \ge 0,$$
     giving $Q(\alpha, u) > Q(0, u) = 3u - 6u^2$ (strictly positive at $u=0$ via $Q(\alpha, 0) = \alpha((\alpha - 3/2)^2 + 3/4) > 0$) and $4u^3 + q(3u - 6u^2) = u\big(4(u - 3q/4)^2 + 3q(1 - 3q/4)\big) \ge 0$.
3. **At most one lower minimum and at most one upper minimum**:
   - On $\{b \le -\alpha\}$, $\partial_b F_{\text{---+}} = \frac{q^2 z^2 ((\alpha+1)z - 3\alpha)}{3\alpha^2\beta}$ and $\partial_b^3 F_{\text{--++}} = 2q/\beta > 0$ yield at most one stationary minimum overall (`---+` only when $\alpha > 2$ and $\beta > 3\alpha/(\alpha+1)$, or `--++`, never both).
   - On $(-\alpha, 0) = \text{-+-+} \cup \text{-+++}$, $\partial_b^3 F_{\text{-+-+}} = 2q(\alpha+1)/\alpha^2 > 0$ and $\partial_b^3 F_{\text{-+++}} > 0$ (all positive coefficients in cone variables $(S, \alpha+b, \beta+b, -b)$), $\partial_b^2 F_{\text{-+++}}(0^-) = 2(1-S^2) > 0$, and $\partial_b^2 F_{\text{++++}} = 2 > 0$. Thus on $\{ \alpha + b \ge 0 \}$, $g'$ is strictly unimodal down-then-up: there is **at most one local maximum** $b_{\max} \in (-\alpha, 0)$ (preceded by positive slope so $g(b_{\max}) > g(-\alpha) > v(S)$) and **at most one local minimum** $b_{\min} > b_{\max}$.
4. **Global Sublevel Uniqueness Theorem (`T38`)**: Since $F_S(\alpha, \beta, b) \ge f(\alpha) \ge 0$ unconditionally (`T07`), every global minimizer of $L_{S,I,\lambda}$ across **all** $(S, I, \lambda) \in (0,1) \times (0,\infty)^2$ satisfies **both** $F_1 \le \min(1,I)v(S) \le v(S)$ and $F_2 \le \min(1,1/I)v(S) \le v(S)$. On $\{b : F_S(\alpha, +\beta, b) \le v(S)\}$, lower chambers `----`, `---+`, `--++` are empty, $g$ has a **unique** global minimizer $b^* > -\alpha$ with $\partial_b^2 F(b^*) > 0$ (in `-+-+ \cup -+++ \cup ++++`), and no other stationary points exist in that sublevel set.

## Implications for Solvers

- **For fixed-parameter stationary enumeration (`Task 2.2`)**: all 72 chamber pairs—including `--++` and `---+`—must remain retained so non-global or elevated-level critical points (`Witness A–D`) are never dropped.
- **For global minimization across all $(S, I, \lambda)$ (`Phase 3–6`)**: positive-sign chambers `----`, `---+`, `--++` are rigorously prunable from every global optimality search (reducing global positive-$\beta$ branches solely to the upper convex-tail region `-+-+ \cup -+++ \cup ++++`, where at most one competitive local minimum exists per feature).
