# 9.13 — Finite winners and complex isolation

**Verified in Lean.** This closes the finite-fiber and isolation obligations
of [9.13](milestone-9-1-baseline.md) for section 3.2 of the
[master theorem](../results/milestone-8-10-master-theorem.md).
Earlier partial progress reports describe the state at their respective
builds. The numerical upper bounds belong to 9.14.

## Statement review

The results in [MixedBalance](MaisO51/MixedBalance.lean) quantify over
every real input with $0<S<1$, $I>0$, $\lambda>0$. The loss, independent
input law, unconstrained biases, axes and simultaneous sign reversal are
unchanged from [Model](MaisO51/Model.lean). All scale and bias variables
in the complex relaxations range over the entire field. The ratio must
be nonzero. A minimum level always refers to an attained global minimum
of the real physical problem.

| Source requirement | Lean result |
| --- | --- |
| Relax each ordered winner | `ordered_level` gives the four zero equations and reconstruction. `chart_level_complex` preserves them over the complex numbers. See [chart correspondence](milestone-9-13-fixed.md). |
| Include both feature orders and equality | `reverse_rep` transports winners to the admissible dual problem. The non-strict order in `finite_ordered` includes equal magnitudes. |
| Finite complex projection and fixed-ratio fibers | `all_level_projections` combines `finite_affine`, `common_no_pole` and `mixed_no_pole`. `finite_fixed_ratio` covers every nonzero complex ratio. `full_level_finite` unions these fibers over the finite image. |
| Affine elimination | `affine_image` proves equality of the reduced three-coordinate locus and the image under reciprocal ratio and deletion of the centered bias. Its reverse inclusion constructs the centered bias explicitly. `affine_level_finite` transfers finiteness. |
| Complex isolation | `all_level_isolated` isolates each root in the four-coordinate locus. `complex_isolation` and `affine_complex_isolation` allow any cleared zero set agreeing at nonzero ratio. The open neighborhood is in the ambient complex product topology. No determinant, smoothness or multiplicity hypothesis occurs. |
| Finite physical set | `winning_finiteness` proves both finiteness statements in [WinnerTarget](MaisO51/Targets.lean) without projection assumptions. `selected_roots_finite` covers the union of original 72 systems at the selected level. `physical_count` removes the finiteness premise of the sign-count identity. |

There is no restriction excluding tied minima, zero corners, axis
coexistence or singular roots. These conclusions say nothing about
the size of a stationary locus at a losing value.

## Exhaustion of possible escapes

The [original isolation audit](../results/milestone-8-7-isolation-audit.md)
uses projection elimination, subsequences and nine maximal supports.
The [first build](milestone-9-13-progress.md) checks all 35 leading
expressions from the nine v2 rows and proves the corresponding
contradictions. For exhaustiveness this proof uses direct valuation
inequalities. It does not assume that the external support enumeration
is exhaustive or require that the valuation group embed in the reals.

If projection were infinite, `seq_pole` applied to an injective sequence
gives a valuation on complex germs trivial on nonzero constants. The
chosen coordinate has valuation above one. The [fixed-ratio argument](milestone-9-13-fixed.md)
handles scale. For the [affine branch](milestone-9-13-affine.md) the
coordinate is the reciprocal ratio. For the other two branches it is the
strong ratio $r$. Here $|\,\cdot\,|$ denotes this multiplicative valuation.
The [bias estimates](milestone-9-13-dominance.md) and
[common proof](milestone-9-13-common.md) exclude the linear, boundary,
large-scale and small-scale balances when the second output is common.

For the mixed second output write $q=1-s$, $y=H/r$, $z=K/r$, $t=T/r$.
The following cases cover zero coordinates as well as nonzero ones.

1. If $|K|\le1$, `mixed_coefficients` and `mixed_exact` bound both weak
   moments. `weak_bounded_excluded` applies. This includes the mixed
   linear and boundary cases and the faster-than-ratio scale case.
2. Otherwise the weak quadratic forces $|T|>1$ and $|K|=|T|$.
   `mixed_cross_normal` divides the cross equation by $r^2$.
   If $|z|>1$ then $|T|>|r|$, so `strong_unequal` gives $|y|\le1$.
   The weak square dominates. If $|z|\le1$ and $|y|>1$ the strong
   fourth power dominates. Thus `cross_dominance` gives
   $|y|,|z|,|t|\le1$.
3. `top_mixed` proves the four leading expressions have valuation
   strictly below one. This is an exact inequality. In the following
   display $\equiv$ denotes equality modulo terms of valuation below one.
   The displayed $P$ uses the opposite sign to the source value form.

$$
\begin{aligned}
E&=sqy^2+q^2(1+t)y^3/3\equiv0,\\
F&=qz^2+q^2tz\equiv0,\\
P&=sqy^3/3+q^2y^4/12+wqz^3/3\equiv0,\\
Q&=q^2y^4/12+wq^2z^2/2\equiv0.
\end{aligned}
$$

4. If $|z|<1$, $Q$ gives $|y|<1$. Then `strong_square` bounds
   $H^2/r$, and the cross equation bounds $K^2/r$. In
   `mixed_slower` the value equation divided by $r^2$ forces
   $q/3\equiv0$, impossible.
5. If $|z|=1$, $Q$ gives $|y|=1$. The combination
   $-3P+yE+wzF-2tQ$ gives $(1+2t)q^2y^4/12\equiv0$.
   Hence $t\equiv-1/2$. The two bias equations force
   $y\equiv6s/(s-1)$ and $z\equiv(1-s)/2$. The cross equation now
   requires the constant
   $(6s/(s-1))^4+6w((1-s)/2)^2$ to vanish. The real input
   inequalities make it positive. `mixed_unit_exclusion` uses this
   positivity only after the complex cancellation has been resolved.

This treats pattern D and exhausts the mixed possibilities. The final
proof calls the resulting projection theorems directly. It does not
use the Python solver or a numerical root test as an axiom.

## Audit and replay

The six 9.13 receipts cover 122 theorems among 162 declarations in ten
modules, with 79 negative controls. Controls include altered v2 expressions,
missing hypotheses and conclusions, incomplete transcripts, unauthorized
axioms and proof shortcuts. The allowed foundations are `propext`,
@Classical.choice@ and @Quot.sound@. The
[final checker](../experiments/check_m9_13_isolation.py) replays the
parent checks, checks compiled dependencies against the stage outputs
and compares the [final receipt](../certificates/milestone-9-13-isolation-v1.json).
It checks recorded compilation and theorem inventories. The semantic
comparison is given above. No numerical tolerances or random seeds occur.

Run in the problem directory. Each [build](../experiments/run_m9_13_mixed.py)
uses the pinned Lake environment and the preceding verified prefix.
Each compiler records its own output, errors, elapsed time, CPU and
memory samples and exit status. The following sequence rebuilds from
the 9.12 driver without development artifacts.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
function Invoke-IsolationStage([string]$scriptName, [string[]]$stageArgs) {
    $dir = & $py -B -X utf8 "experiments/$scriptName.py" @stageArgs
    if ($LASTEXITCODE) { throw "Build failed in $dir" }
    return $dir
}
$prefix = Invoke-IsolationStage run_m9_12_lean @()
$base = Invoke-IsolationStage run_m9_13_lean @('--base',$prefix)
$stages = @('--prefix',$prefix,'--base',$base)
$fixed = Invoke-IsolationStage run_m9_13_charts $stages
$stages += @('--fixed',$fixed)
$ratio = Invoke-IsolationStage run_m9_13_ratio $stages
$stages += @('--ratio',$ratio)
$bounds = Invoke-IsolationStage run_m9_13_dominance $stages
$stages += @('--bounds',$bounds)
$common = Invoke-IsolationStage run_m9_13_balance $stages
$stages += @('--common',$common)
$run = Invoke-IsolationStage run_m9_13_mixed $stages
& $py -B -X utf8 experiments/check_m9_13_isolation.py @stages --run-dir $run
if ($LASTEXITCODE) { throw "Isolation audit failed" }
```
