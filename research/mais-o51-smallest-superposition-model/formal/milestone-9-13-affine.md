# 9.13 — Affine projection and weak-signal bounds

This extends the [fixed-ratio proof](milestone-9-13-fixed.md). The source
is sections 1–4 of the [isolation audit](../results/milestone-8-7-isolation-audit.md).
In [RatioBounds](MaisO51/RatioBounds.lean) a valuation is multiplicative
and trivial on nonzero complex constants. The value group can have
arbitrary rank.

## Statement comparison

**Verified for the affine chart.** For every admissible $p$ and attained
minimum $m$, `finite_affine` proves `FiniteProjections p m .affine`.
This includes the entire complex ratio image away from zero and finite
scale fibers for every positive physical ratio. The argument accepts
singular roots. In particular `isolated_level` applies directly.

The stored coordinates have strong signal $x$, weak signal $1/x$.
For the affine branch the source ratio is $r=1/x$. An infinite set of
$x$ gives an injective sequence of reciprocals. `seq_pole` applied to
that sequence gives $0<|x|<1$. Thus $|r|>1$. Stationarity of the
affine bias gives $K=1-(1-s)(T+1-1/x)/2$. The identity
`affine_elimination` substitutes this in both moment equations. With
$d=w v$ and $C=(1-s)/3+d-m$, the equations become

$$
 A_c+d r^2-C T^2=-(d+2L),\qquad B_c+2dr-2CT=0 .
$$

Here $d\ne0$ since importance and variance are positive. Also $C\ne d$
since $m\le v<(1-s)/3$. No strict improvement over the axis is required.

* If $|T|\le1$, the second equation multiplied by $x$ expresses a
  nonzero constant times $H^4/x$ as a bounded term plus a bounded
  coefficient times $H$. Thus $|H|\le1$ and $H^4/x$ stays bounded.
  So does $A_c$, contradicting the unbounded $dr^2$ in the first equation.
* If $|T|>1$, `small_signal_common` uses the bias cubic to bound $H$
  and $H^3/x^2$. `bound_small_moments` then bounds both moments by one.
  `pole_linear_contradiction` uses the cross equation to get $|T|=|r|$.
  Multiplying the value difference by $C$ and subtracting
  $(dr+CT)(dr-CT)$ gives $d(C-d)r^2$, whose valuation exceeds $|r|$.
  This rules out the remaining case, including the affine v2 pattern.

**Verified auxiliary mixed bound.** For a signal of valuation at most
one, a scale of valuation greater than one and $s\ne1$, the mixed
quadratic has unit leading coefficient, linear coefficient of valuation
$|T|$ and constant term of valuation at most $|T|$. Therefore either
$|K|\le1$ or $|K|=|T|$. The common and mixed varying-ratio projections
remain separate open claims.

## Replay

Use the three prior build paths from the [fixed-ratio replay](milestone-9-13-fixed.md),
retaining its output directory as `$fixed`. The [driver](../experiments/run_m9_13_ratio.py)
checks those receipts before compiling. The [checker](../experiments/check_m9_13_ratio.py)
verifies the [affine receipt](../certificates/milestone-9-13-affine-v1.json)
and rejects seven missing clauses, a placeholder, a forged axiom and a
truncated transcript. The same classical foundations as the parent proof
are allowed. These are exact proofs without random seeds or tolerances.

```powershell
$run = & $py -B -X utf8 experiments/run_m9_13_ratio.py --prefix $prefix --base $base --fixed $fixed
if ($LASTEXITCODE) { throw "Affine build failed" }
& $py -B -X utf8 experiments/check_m9_13_ratio.py --prefix $prefix --base $base --fixed $fixed --run-dir $run
if ($LASTEXITCODE) { throw "Affine audit failed" }
```
