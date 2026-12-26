# Milestone 9.6 | Axes and global attainment

**Verified in Lean.** [Attainment.lean](MaisO51/Attainment.lean)
proves `MaisO51.attainment_target : MaisO51.AttainmentTarget`.
This establishes Task 1 of the [original question](../PROBLEM.md) and
the axis and compactness claims of [§1 of the master theorem](../results/milestone-8-10-master-theorem.md).
The remaining three conjuncts of [MasterStatement](MaisO51/Targets.lean)
are **unverified in Lean** at this stage. They concern the complete
winner classification, disappearance and the phase diagram.

## Quantifiers and correspondence

For every [admissible](MaisO51/Model.lean) $p=(S,I,\lambda)$,
$0<S<1$, $I>0$, $\lambda>0$. The competitors are all real
$(w_1,w_2,b_1,b_2)$. Write $q=1-S$, $\mu=q/2$,
$v=q/3-\mu^2$ and $A=\min(1,I)v$. The baseline proves $0<v<q/3$.
The proof uses the [mixed probability law](MaisO51/Probability.lean),
the [scalar decomposition](MaisO51/Reduction.lean) and the
[exact scalar bounds](MaisO51/Scalar.lean). It makes no assumption
about a winning sign, an active corner, positive biases, or a bound
on the competitors.

The unchanged target introduces $p$ and its admissibility, followed
by these five requirements in order.

| Requirement | Lean proof and scope |
|---|---|
| A global minimizer exists | `winner_exists` produces a configuration whose original loss is at most that of every competitor. |
| Compactness of the axis sublevel | `sublevel_compact` applies to the image under `coords` of exactly $\{z:J_p(z)\le A\}$, in the ordinary real product topology. |
| The specified axis family is nonempty | `axis_family_exists` selects a family using the total order of $I$ and $1$. |
| Every axis configuration costs at least $A$ | `axis_lower` handles the two alternatives in $w_1w_2=0$, including their intersection. |
| Equality on the axes is characterized in both directions | `axis_family_exact` proves membership iff the point lies on an axis and its loss equals $A$. |

## Exact axes and biases

By `dropped_error` the missing coordinate costs at least $v$, with
equality exactly at bias $\mu$. For the other output, `scalar_zero_iff`
forces a unit squared weight and zero bias when its loss vanishes.
The penalty vanishes on either axis. Positivity of $I$ and $v$ makes
the component equalities necessary. `axis_family_value` checks each
listed tuple directly and `axis_family_exact` proves exhaustiveness.

| Importance | All configurations attaining the axis minimum, in physical order |
|---|---|
| $0<I<1$ | $(\pm1,0,0,\mu)$ |
| $I=1$ | $(\pm1,0,0,\mu)$ and $(0,\pm1,\mu,0)$ |
| $I>1$ | $(0,\pm1,\mu,0)$ |

At $w_1=w_2=0$, `zero_weights_loss` gives
$(1+I)v+((b_1)_+-\mu)^2+I((b_2)_+-\mu)^2$.
`zero_weights_strict` shows strict excess over $A$ for all biases.
The table is a classification within the axes. Whether an off-axis
point beats or ties $A$ is a separate question.

## Uniform bounds and continuity

Write $a=w_1^2$, $c=w_2^2$, $r=w_1w_2$ and put
$\rho=\sqrt{3v/q}$, $U=(1+\rho)/(1-\rho)$.

1. `axis_benchmarks` gives $A\le v$ and $A\le Iv$. On $J_p\le A$,
   `sublevel_errors` bounds each unweighted scalar error by $v$ using
   nonnegativity of the other error and the penalty.
2. `signal_ratio_lt` and `signal_cap_ge` prove $\rho<1$ and $U\ge1$.
   For $a>1$, the scalar floor forces $(a-1)/(a+1)\le\rho$.
   For $a\le1$ the bound is immediate. `signal_bound` and
   `sublevel_signals` yield $a,c,|r|\le U$.
3. `joint_restrict_square` restricts the full mixed law to $[0,1]^2$
   without changing it. `scalar_dead` shows $b\le-(a+|r|)$ forces
   error $q/3>v$. `scalar_atom_bound` retains the nonnegative
   contribution $S^2(b_+)^2$ at the origin. `bias_bounds` gives
   $-2U<b_i\le\sqrt v/S$ for either output.
4. `sublevel_box` places the sublevel in a closed product of intervals,
   $[-\sqrt U,\sqrt U]^2\times[-2U,\sqrt v/S]^2$.
   The box depends only on $S$. The strict lower bias inequality has
   been weakened here only to place the set inside a compact box.
5. `Physical` is the real fourfold product, `unpack` reconstructs
   the configuration in the same order as `coords`, and `physicalLoss`
   is the original objective in these coordinates. `loss_continuous`
   uses joint continuity of the squared ReLU errors, continuity of a
   parametric integral over compact support and the continuous penalty.
   `mem_axisSublevel` identifies the image with the corresponding
   closed sublevel, so `sublevel_compact` follows.

## Attainment and failure of global coercivity

`sublevel_nonempty` uses an axis witness at $A$. The extreme value
theorem gives a minimum on this compact set. `winner_exists` compares
it against every physical tuple, using the restricted minimum for
points in the set and strict excess over $A$ outside it.
`winner_sublevel` places every global winner in the same sublevel.
`minimum_value_unique` proves $\exists!m,\ \mathrm{MinimumAt}(p,m)$
by comparing two winning witnesses. This allows ties between tuples.

**Disproved.** Global coercivity fails for every admissible $p$.
`escape_loss` evaluates the path $(0,0,-k,-k)$ for $k\ge0$ at the
constant $(1+I)q/3$. `loss_not_coercive` proves that this path leaves
every compact set and refutes convergence of the loss to $+\infty$
along the cocompact filter. These points lie above the axis benchmark.

## Verification and replay

Run from the problem directory using the shared pinned Lake environment.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_6_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_6_attainment.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Attainment audit failed" }
```

The [driver](../experiments/run_m9_6_lean.py) builds nine local
modules in a fresh directory under Lean 4.19.0 with warnings as
errors. Each compiler has output and error logs, an exit record and
independently sampled elapsed time, CPU, current and peak memory.
The [checker](../experiments/check_m9_6_attainment.py) replays
[9.5](../certificates/milestone-9-5-scalar-v1.json) and compares
the [9.6 receipt](../certificates/milestone-9-6-attainment-v1.json).
It inspects 36 named declarations including 29 theorems. The 28
new negative controls comprise 22 missing clauses, a changed atom
coefficient, reversed coercivity, a placeholder, two disallowed axiom
reports and an incomplete transcript. The text tests and hashes
supplement Lean's proof checks and the semantic comparison above.

The permitted foundations for `#print axioms` are `propext` for
propositional extensionality, `Quot.sound` for quotient soundness
and `Classical.choice` for nonconstructive reasoning. The existence
theorem supplies no finite algorithm for computing all minimizers.
Milestone 9.7 addresses the truncated-power moments and scalar
extensions, including their boundary agreements.
