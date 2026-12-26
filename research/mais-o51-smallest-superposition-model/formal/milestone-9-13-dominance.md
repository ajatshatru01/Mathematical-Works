# 9.13 — Bounds for the varying ratio

**Verified intermediate results.** [Dominance](MaisO51/Dominance.lean)
continues the [affine proof](milestone-9-13-affine.md) for the two
remaining systems in [sections 2–4](../results/milestone-8-7-isolation-audit.md).
The ratio $r$ is the strong signal and the weak signal is $1/r$.
All variables are in the sequence field with a multiplicative valuation
trivial on nonzero complex constants.

* `strong_rescale` divides the common equation by $r^2$ for $r\ne0$.
  In $y=H/r$ the leading coefficient is $q^2(1+T/r)/3$.
  For $s\ne1$, $|r|>1$ and $|T|\ne|r|$, its valuation is exactly
  $\max(1,|T/r|)$. The other coefficients are bounded by this maximum.
  `strong_unequal` therefore gives $|H/r|\le1$.
* `weak_mixed_bound` gives $|K|\le1$ if the mixed signal and scale
  have valuation at most one and $s\ne1$. The leading coefficient
  $1-s$ is a unit, and all lower terms have bounded coefficients.
* `strong_square` assumes $s\ne0,1$, $|r|>1$, $|T/r|\le1$ and
  $|H/r|<1$. Divide the common equation by $r$. The factor
  $sq+q^2(1+T/r)(H/r)/3$ of $H^2/r$ has valuation one.
  The remaining terms are bounded, so $|H^2/r|\le1$.

The strict hypotheses matter. When $|T|=|r|$ the cubic coefficient
can vanish. When $|H|=|r|$ the second factor can lose its unit
property. The coupled value and cross equations still need to exclude
all remaining balances.

The [driver](../experiments/run_m9_13_dominance.py) verifies the previous
receipt and uses its compiled modules. The [checker](../experiments/check_m9_13_dominance.py)
checks the [receipt](../certificates/milestone-9-13-dominance-v1.json),
both the affine and dominance driver hashes, all eight transcripts and
nine negative controls. The parent receipt records the chart driver.
The extra hash here pins the affine driver too. Only the standard Lean
foundations are permitted. With the previous build directory in `$ratio`,
run the following in the problem directory.

```powershell
$run = & $py -B -X utf8 experiments/run_m9_13_dominance.py --prefix $prefix --base $base --fixed $fixed --ratio $ratio
if ($LASTEXITCODE) { throw "Dominance build failed" }
& $py -B -X utf8 experiments/check_m9_13_dominance.py --prefix $prefix --base $base --fixed $fixed --ratio $ratio --run-dir $run
if ($LASTEXITCODE) { throw "Dominance audit failed" }
```
