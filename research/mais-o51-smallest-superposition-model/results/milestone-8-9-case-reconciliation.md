# Milestone 8.9 · Master theorem and established cases

**2026-12-24 · Verified under the cited dependencies.** This addendum
updates conclusions II and III of the [8.3 master theorem](milestone-8-3-master-theorem.md)
for final assembly. The frozen statement remains reproducible. The five
fixed global cases, six equal-importance regimes and audited rays agree
with the strengthened conclusions. Section 4 proves strict separation
between five restricted endpoints and their global thresholds.

## 1. Statement for assembly

Use the objective and independent input law in master §1 for every
$p=(S,I,\lambda)$ with $0<S<1$, $I,\lambda>0$. Write $q=1-S$,
$v=q/3-q^2/4$, $A=\min(1,I)v$, $j=\min(I,1/I)$ and $M=\max(1,I)$.
Let $m$ be the minimum, $W$ its full physical fiber and $n$ the number
of distinct off-axis winning orbits under simultaneous weight reversal.
Biases are retained. Exchange of the features is a separate operation.

**I and the selection part of II remain unchanged.** The
[coverage proof](milestone-8-4-coverage-audit.md) gives compactness of
the sublevel through $A$, attainment and exhaustive candidate generation.
[Selection and recovery](milestone-8-5-selection-audit.md) compare all
values, retain every equality and reconstruct physical tuples. Neither
step relies on finiteness of all stationary points.

**II and §§3, 5.** Use the maximum off-axis list length 640, with repeated
labels allowed on distinct orbits. At every fixed parameter triple,

$$
n(p)\le640,\qquad
\# W(p)=2\left[n(p)+\mathbf1_{\{m(p)=A\}}
              (1+\mathbf1_{\{I=1\}})\right]\le1284 .
$$

The [isolation proof](milestone-8-7-isolation-audit.md) uses the
[exact escape record](../certificates/milestone-8-7-escape-v2.json).
The superseded v1 calculation contained floating coefficients and is
excluded. After isolation at the winning level, the lifted degree products
give the following bounds.

| Output paired with a common output | Degrees | Lifts per root | Assignments | Contribution |
|---|---|---:|---:|---:|
| Common | 5, 5, 6, 4 | 2 | 1 | 300 |
| Mixed | 5, 4, 6, 4 | 4 | 2 | 240 |
| Affine | 5, 5, 4 | 2 | 2 | 100 |

Common/common uses feature 1 first for either magnitude order. The other
charts require each choice of common feature. Artificial lift signs divide
the degree product. Physical reversal doubles the orbit count after adding
the winning axes. This improves both earlier caps of 4,592 orbits and
9,184 quadruples. Sharpness is unverified.

**III and §4.** The unique disappearance threshold satisfies

$$
0\le C(S,I)<A,\qquad C(S,I)=M C(S,j).
$$

In normalized order, a positive threshold with only axes at equality
satisfies $C(S,j)\le(j-q)v/2$. The [axis-limit argument](milestone-8-6-disappearance-audit.md)
proves this by taking subthreshold winners to the axis. At a positive
attained off-axis tie the strict tail exclusion at $jv$ already forces
$C<jv$. The zero case follows from $A>0$. Multiplying by $M$ restores
physical units. The closed search interval $[0,A]$ and the master
predicate for its unique cut remain valid. Strict improvement occurs
exactly on $(0,C)$. At $C>0$ retain the optimal axes and every selected
off-axis tie. Above $C$ only optimal axes remain. No positive endpoint
exists for $C=0$.

**IV and §§5–6.** The event predicates and ordered semialgebraic
description remain unchanged. The [decision audit](milestone-8-8-exact-decision-audit.md)
supplies the projection, lifting and arithmetic review under its stated
assumptions. Finite exact computation at algebraic inputs assumes exact
library operations and sufficient resources. The theorem specifies real
inputs symbolically. The reviews in 8.4–8.8 resolve the corresponding
scheduled items in master §8. They give no practical runtime bound.

## 2. Fixed cases and multiplicity conventions

The [fixed replay](../certificates/milestone-8-9-fixed-v1.json)
identifies each independently certified winner with its inverse
representation. In the table $a$ counts axis sign orbits. Codes follow
physical feature order for the displayed representative. At equal
importance an asymmetric family also includes the exchanged representative.

| $S$ | $I$ | $\lambda$ | Off-axis representative | $n$ | $a$ | Physical count |
|---|---|---|---|---:|---:|---:|
| $1/5$ | 1 | $1/200$ | common/affine, feature 1 stronger | 2 | 0 | 4 |
| $1/3$ | 1 | $3987/10^6$ | common/common, feature 1 stronger | 2 | 0 | 4 |
| $4/5$ | 5 | $1/100$ | mixed/common, feature 2 stronger | 1 | 0 | 2 |
| $1/2$ | 1 | $1/100$ | symmetric common/common | 1 | 0 | 2 |
| $3/5$ | 1 | [algebraic tie](../certificates/exact-tie-three-fifths.json) | symmetric common/common | 1 | 2 | 6 |

For the first three rows the replay recomputes the original stationary
root and proves strict containment of the inverse reconstruction in the
independent uniqueness box. Rational interval bounds on $w_1^2,t,b_1,b_2$
with $t=|w_1w_2|$ give $w_2^2=t^2/w_1^2$, the stronger feature and all
eight strict corner signs. For the last two rows the symmetric loss identity
and quotient-ring transports agree, with denominators checked for
invertibility. Master §7 independently gives the degree-seven half-case
witness. The [full global suite](../certificates/global-suite-replay.json)
supplies the exclusions. The tie polynomial alone certifies no global
comparison.

Some historical reports count families under feature exchange in
their minimizer_orbits field. At equal importance a symmetric family,
an asymmetric pair and the axes contribute respectively one, two and
two sign orbits. Thus the last row's two families give three sign orbits.
The [equal-importance diagram](milestone-4-complete.md) uses these counts
throughout. Below $C$ the three-entry lists give the counts before,
at and after the exchange.

| Sparsity | Below $C$ | At $C$ | Above $C$ |
|---|---|---:|---:|
| $0<S<S_0$ | 4 | 8 | 4 |
| $S_0\le S\le S_2$ | 4 | 4 | 4 |
| $S_2<S<S_x$ | 2, 6, 4 | 4 | 4 |
| $S_x\le S<S_B$ | 2 | 6 | 4 |
| $S=S_B$ | 2 | 10 | 4 |
| $S_B<S<1$ | 2, 6, 4 | 8 | 4 |

At the [triple point](milestone-4-sparse-exchange.md), $n=3,a=2$.
The six-way interior exchange instead has $n=3,a=0$. A six-way
disappearance tie has $n=1,a=2$. Equal counts can describe different
events. The global location and uniqueness of the boundaries use the
established diagram.

## 3. Rays, orientations and exceptional fibers

The [ray replay](../certificates/milestone-8-9-rays-v1.json) checks the
following comparisons. Swapping from normalized importance $j$ to $1/j$
reverses the feature labels and multiplies penalties, thresholds and
losses by $1/j$. Counts are unchanged.

- **Coexistence.** At $(3/5,9/10)$ the [27-panel proof](../certificates/unequal-three-fifths-ray-replay.json)
  and [threshold enclosure](../certificates/unequal-three-fifths-threshold.json)
  give 2, 4, 2 configurations below, at and above $C$. The rational
  witness of 8.6 gives $7/300<1/40<C$ independently of the narrow
  enclosure. The limiting-axis estimate forces coexistence. The count
  of one off-axis orbit at equality uses the global proof. The two
  enclosures and the anchor point at $1/100$ rescale by $10/9$.
- **Continuous disappearance.** At $(3/10,99999/100000)$ the
  [ordered output](../certificates/certified-low-ray-output-v2.json)
  gives $0<T<\alpha<C<3989867/240000000=(j-q)v/2$, where $\alpha$
  denotes the activation event stored as A. The seven consecutive open
  cells and event sections have counts 2, 4, 2, 2, 2, 2, 2. Exchange
  has two common/common orbits. Activation has one common/affine orbit
  with the zero corner assigned plus. At disappearance only the first
  axis wins. All three root contractions, three point comparisons and
  reciprocal reconstruction checks replayed. Whole-ray exclusion uses
  the [established proof](../certificates/unequal-low-complete-ray-v6.json).
- **Axis only.** The [assembled ray](../certificates/completeness-assembled-ray-v1.json)
  at $(3/5,1/50)$ has $C=0$, value $7/3750$, two configurations and
  twenty false event flags. At $S=1/2,I=1,\lambda=A=5/48$ both axes
  give four configurations by the strict tail theorem.
- **Sparse participation.** The [all-rays certificate](../certificates/unequal-sparse-all-rays-v1.json)
  covers $0<q\le2^{-60}$ and $0<j\le q$. At $q=j=2^{-60}$ and
  $\lambda=q^2/10$ the [point and dual](../certificates/participating-sparse-output-v1.json)
  share an isolating box and equations. Reversed weights, biases and
  chambers match. The dual loss has the same numerator and $q$ times
  the denominator. Each point has one off-axis orbit.
- **Singular interface.** The [seam witness](singular-interface-winner.md)
  at $S=4/5$ has Hessian nullity one. Two adjacent formulas describe
  one orbit with two representatives. The 2,829 exclusion leaves and
  local guards were replayed in 8.7. This example is distinct from the
  fixed rational input in §2.

## 4. A stricter lower bound from the restricted examples

**Verified deduction.** Fix $S=1/2$, take weights $(1,-1)/\sqrt2$ and
both biases $h/2$, $0<h<1$. The first prediction is $(X-Y+h)_+/2$.
By symmetry the two unweighted errors are equal. Put
$e(x,y)=(x-(x-y+h)/2)^2$. Each of the four mixture components has weight
$1/4$. Their contributions before weighting are $e(0,0)$,
$\int_0^1 e(x,0)\,dx$, $\int_0^h e(0,y)\,dy$ and

$$
\int_0^{1-h}\left[\int_0^{x+h}e(x,y)\,dy+x^2(1-x-h)\right]dx+
\int_{1-h}^1\int_0^1 e(x,y)\,dy\,dx .
$$

Consequently each error equals
$F(h)=5/64-h/8+3h^2/32+h^3/12-h^4/64$.
At $h=7/16$ its value is $601309/12582912$ and its derivative is
$-23/65536$. The penalty contributes $\lambda/2$. At any positive

$$
L(I)=2\left[\min(1,I)\frac5{48}-(1+I)\frac{601309}{12582912}\right]
$$

this trial ties the axis at $\lambda=L(I)$. Increasing $h$ slightly
strictly improves it there. Thus $C(1/2,I)>L(I)$ whenever $L(I)>0$.

For each of $I=9/10,10/9,1,\sqrt{9/10},\sqrt{10/9}$ exact comparison
gives $0<c_{\rm restricted}<L(I)$ using the [8.8 endpoints](../certificates/milestone-8-8-rays-v1.json).
In particular
$C(1/2,1)>18017/1048576>1291/90112$.
The $I=1/2$ restricted endpoint is zero and $L(1/2)<0$. These tests
leave that global threshold undetermined. This argument uses a feasible
competitor only and makes no claim that its biases minimize globally.

## 5. Reproduction and scope

The [fixed checker](../experiments/check_m8_9_fixed.py) reruns master §7
and the [historical reconciliation](established-case-reconciliation.md),
including its 157 evidence hashes. The [ray checker](../experiments/check_m8_9_rays.py)
also evaluates the trial integral independently of the chamber formula.
The [statement checker](../experiments/check_m8_9_reconciliation.py)
checks the 8.2 dependency graph, the 16 accepted audit receipts from
8.4–8.8, the six diagram rows, the degree arithmetic and this addendum.
The three checks contain 19 direct negative controls in addition to
the controls in their dependencies. The general conclusions rely on
the cited proofs. Earlier global covers are inherited. The unrestricted
anchor selector benchmark, independent external review and publication
remain outside this verification.

Run from the problem directory using the repository environment with
Python 3.13.4, SymPy 1.14.0, python-flint 0.9.0, z3-solver 4.16.0.0 and
NumPy 2.5.5. The deterministic inverse proposals start at box midpoints
with 80-digit precision, tolerance $10^{-65}$ and at most 60 steps.
Exact rational contraction with radius $10^{-25}$ and strict enclosure
decide acceptance. No random search is used.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
foreach ($job in @('fixed','rays','reconciliation')) {
    $logs = "experiments/output/m89-" + [guid]::NewGuid().ToString("N")
    & $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B -X int_max_str_digits=0 "experiments/check_m8_9_$job.py"
    if ($LASTEXITCODE -ne 0) { throw $job }
}
~~~
