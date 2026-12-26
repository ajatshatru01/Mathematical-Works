# 9.13 — Common row projection

**Verified in Lean.** [Balance](MaisO51/Balance.lean) proves
`common_no_pole` for all admissible parameters and every attained
minimum. By `projections_of_no_pole` this proves the finite projection
required in section 3.2 of the [master theorem](../results/milestone-8-10-master-theorem.md)
when the second code is common. The [fixed-ratio proof](milestone-9-13-fixed.md)
covers the complex fibers. This argument works for valuations of arbitrary
rank, replacing the need for a separate real weight enumeration in this chart.

Write $r$ for the strong signal, $H,K$ for the bias coordinates,
$T$ for scale and assume $|r|>1$. Put $q=1-s$, $d=q/3$,
$C=(1+w)q/3-m$. Then $C>d>0$ by the axis comparison. The absolute
value notation denotes the valuation, trivial on nonzero complex constants.

* If $|T|>1$, the weak common moments have valuation at most one by
  [the small-signal bound](milestone-9-13-affine.md). If $|T|>|r|$,
  [the strong bound](milestone-9-13-dominance.md) gives $|H|\le|r|$.
  `remove_quartic` takes $3P_0+HE_1-(r+4T)Q_0$. The quartic and
  cubic cancel. After division by $T^2$, the remainder beside $5C$
  has valuation strictly below one. This contradicts $C\ne0$.
* When $|T|\le|r|$ and the weak moments are bounded, `bounded_cross_strong`
  divides $Q_0$ by $r^2$. The fourth power of $H/r$ has a unit
  coefficient and all lower terms are strictly smaller for $|H/r|\ge1$.
  Thus $|H/r|<1$, including the case of equal scale and ratio valuations.
* When $|T|\le1$, the strong bias bound gives $|H/r|\le1$. Now $Q_0/r^2$
  bounds $K$ because the weak quartic has a unit coefficient. Therefore
  $|A_2/r^2|<1$. The value equation bounds $A_1/r^2$. In
  `small_scale_strong` the combination of the common bias and value
  equations cancels the fourth power, forcing $|H/r|<1$. This covers
  the weak cubic degree drop at $T=-1/r$.
* `exclude_small` now applies in both regimes. The bound on $H^2/r$
  gives $|A_1/r^2-d|<1$ and $|B_1/r-2d|<1$.
  With $t=T/r$, $|d-Ct^2|<1$ implies $|T|>1$ so the weak moment
  bound applies. Hence $|2d-2Ct|<1$. The identity
  $2C(d-Ct^2)-(d+Ct)(2d-2Ct)=2d(C-d)$ contradicts $d\ne0$ and $C\ne d$.

The [driver](../experiments/run_m9_13_balance.py) consumes the preceding
[dominance build](milestone-9-13-dominance.md) as `$bounds`.
The [checker](../experiments/check_m9_13_balance.py) compares the
[receipt](../certificates/milestone-9-13-common-v1.json) including
17 declarations, 16 theorems and nine negative controls. No new
foundations are used. The mixed projection is a separate obligation.

```powershell
$run = & $py -B -X utf8 experiments/run_m9_13_balance.py --prefix $prefix --base $base --fixed $fixed --ratio $ratio --bounds $bounds
if ($LASTEXITCODE) { throw "Common build failed" }
& $py -B -X utf8 experiments/check_m9_13_balance.py --prefix $prefix --base $base --fixed $fixed --ratio $ratio --bounds $bounds --run-dir $run
if ($LASTEXITCODE) { throw "Common audit failed" }
```
