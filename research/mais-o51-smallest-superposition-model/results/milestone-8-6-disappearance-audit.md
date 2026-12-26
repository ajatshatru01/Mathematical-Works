# Milestone 8.6 · Disappearance, participation and boundary events

**2026-12-24 · Verified under the dependencies below.** This audits
[master §§4–5](milestone-8-3-master-theorem.md). The short axis-limit
argument in §3 also gives strict $C<A$ and an independent proof of
coexistence for $(S,I)=(3/5,9/10)$.

## 1. Strict improvement and the cutoff

Fix $0<S<1$, $I>0$ and the independent inputs of the master theorem.
Write $q=1-S$, $\mu=q/2$, $v=q/3-q^2/4>0$, $A=\min(1,I)v$,
$a=w_1^2$, $c=w_2^2$, $t=|w_1w_2|$ and $L_0=F_1+IF_2$.
The loss at penalty $\ell>0$ is $J_\ell=L_0+2\ell t^2$.
Use [attainment, the uniform box and scalar bound](milestone-8-4-coverage-audit.md)
and [exact selection](milestone-8-5-selection-audit.md). These inputs
suffice without isolated stationary points.

Under feature exchange, divide the loss by $I$ and replace
$(I,\ell)$ by $(1/I,\ell/I)$. Thus $C(S,I)=I C(S,1/I)$.
Use $j=\min(I,1/I)$ in normalized order and return to original units
by multiplying values and thresholds by $\max(1,I)$.

In normalized order put $a_0=\min(a,1)$ and $c_0=\min(c,1)$. At $\ell\ge jv$
and $t>0$ the [conditional scalar bound](scalar-reduction-theorems.md) gives

$$
J_\ell>v[(1-a_0)^2+j(1-c_0)^2+2ja_0c_0]
=jv+v[(1-a_0-jc_0)^2+j(1-j)c_0^2].
$$

For signals at most one, a nonconstant conditional shift cannot equal the
unique minimizing shift almost surely. For larger signals the scalar lower
bound is already positive. The penalty uses $ac\ge a_0c_0$. Hence strictness
also holds at $\ell=jv$, even for $j=1$.

In original units, $B(\ell)$ means a positive penalty admitting a candidate
of value strictly below $A$. By selection this is equivalent to existence
of **any** configuration with $J_\ell<A$. Such a tuple has $t>0$.
Its positive margin survives all smaller positive penalties and all increases
less than $(A-J_\ell)/(2t^2)$. It need not remain stationary after the
change. Thus the improvement set is empty or $(0,C)$ with $0<C\le A$.
Take $C=0$ for the empty set. At positive $C$ axes win. An off-axis tie
at any $\ell>C$ would beat the axes at $(C+\ell)/2$, a contradiction.

**Code correspondence.** The [graph](../solver/critical_minimizer_graph.py)
uses strict subaxis comparison, then tests $d\ge0$, absence of improvement
above $d$, and, for $d>0$, an improvement in $(d-\varepsilon,d]$ for
every $\varepsilon>0$. The master uses an open right endpoint and adds
$d\le A$. The absence test and persistence to the right imply $\neg B(d)$.
If $d>A$, choosing $\varepsilon=d-A$ contradicts the approach test.
Thus the two formulations agree. If $d<C$, a larger improvement exists.
If $d>C$, take $\varepsilon=d-C$. The candidate $d=C$ passes, including
zero through the separate zero branch. This proves both directions.

## 2. Boundary winners and participation

For $t>0$ define $R=(A-L_0)/(2t^2)$. Strict improvement means $\ell<R$,
so $C=\max(0,\sup R)$. For $C>0$ a tuple achieves $R=C$ exactly when
it is an off-axis co-winner at $C$. This avoids any assumption of attainment
of a supremum on an open set. For winners at $\ell<C$ and $C$, adding their
two optimality inequalities gives
$2(C-\ell)(t_C^2-t_\ell^2)\le0$. Thus every positive $t_C$ bounds all earlier
winning magnitudes from below. If there is no such $t_C$, all winners
approach the optimal axis set as $\ell\uparrow C$. Otherwise a sequence
bounded away from that set has a convergent subsequence by the uniform
box. Comparison against each fixed competitor passes to the limit by
continuity and gives an axis winner, a contradiction. This is convergence
in distance to a set and does not require a unique limiting sign or feature.

For a fixed shape in the [scale selector](milestone-5-finite-threshold.md),
write $L_0=K-2tB+t^2H$, $D=K-A>0$. For live shapes with $B>0$,

$$
\frac{B^2/D-H}{2}-R=\frac{(Bt-D)^2}{2Dt^2}.
$$

The maximizing scale is $D/B$. Strict improvement for some scale is
equivalent to $B^2>D(H+2\ell)$. At a positive threshold use equality
for all co-winners. A fixed shape with $B\le0$ cannot improve.
The unrestricted graph argument above needs no zero-penalty classification.

In normalized order a strict gain at some positive penalty requires
$t>0$, $F_2<v$ and $F_1<j(v-F_2)$. Conversely choose a penalty strictly
between zero and the positive margin divided by $2t^2$. Consequently

$$
C(S,j)>0\quad\Longleftrightarrow\quad
j>I_*(S)=\inf_{t>0,\ F_2<v}\frac{F_1}{v-F_2}.
$$

At equality no tuple gives a strictly smaller ratio, including when the
infimum is unattained. The [clipped trial](milestone-8-2-lemmas.md)
with weights $(1,-1)/\sqrt2$ and biases $\mu$ has
$F_1+F_2=v-qS^4(1/3+q/4)/2$ and penalty $\ell/2$. Thus the ratio domain
is nonempty, $I_*<1$ and $C(S,1)\ge qS^4(1/3+q/4)$.
Matching the axis at the trial endpoint alone would not prove optimality.

For the [lower bound](milestone-5-unequal-participation.md), suppose a
strict improvement exists with $j\le1/4$. Then $F_1<v/4$ forces $a>1/2$
and $v-F_2\le v\min(1,2c)\le v\min(1,4t^2)$. The first inequality uses
the scalar bound for $c\le1$ and nonnegative loss otherwise.
Pair uniform interfering inputs $y,y+2/3$ for $0\le y\le1/3$ at target $x$.
If either prediction vanishes their squared errors sum to at least $x^2$.
Otherwise the prediction gap has magnitude $2t/3$, giving at least $2t^2/9$.
With $h=\min(1,4t^2)>0$ both cases give at least $h\min(x^2,1/18)$.
The paired intervals are disjoint. Therefore

$$
F_1\ge\frac{q^2 h}{3}\int_0^1\min(x^2,1/18)\,dx
=\frac{q^2 h}{54}(1-\sqrt2/9).
$$

This excludes strict gain through and including
$b=\min\{1/4,q^2(1-\sqrt2/9)/(54v)\}$. Hence $0<b\le I_*<1$.
The last normalized zero-threshold importance is exactly $I_*$.
The [whole-ray shortcut](../solver/axis_ray_reduction.py) correctly includes
$b$. Its equality case need not identify $I_*$. The older
[threshold shortcut](../solver/disappearance_selector.py) uses strict slack
when it also excludes finite unregularized maximizers.

## 3. An independent check at a limiting axis

**Verified deduction.** In normalized order, at a positive threshold without
coexistence,

$$
 C(S,j)\le (j-q)v/2 .
$$

Take winners from below converging to the first axis as in §2. At $j=1$
exchange features if necessary. Then $a\to1$, $b_1\to0$, $t\to0$,
$c=t^2/a$ and $b_2\to\mu>0$. The weak output eventually stays active
everywhere, so centering gives $F_2\ge v[(1-c)^2+t^2]$.
For any fixed $0<\delta<1$, eventually the first output stays active
on $X\ge\delta$ for all $Y$ since $a\delta+b_1-t>0$.
There, conditioning on $X$ leaves residual variance $t^2v$ from $Y$,
with either sign of interference. Thus $F_1\ge q(1-\delta)t^2v$.
As $\ell<R$,

$$
 2\ell<jv(2/a-t^2/a^2-1)-q(1-\delta)v.
$$

Pass first to the limit along the sequence, then let $\delta\downarrow0$.
No rates on biases or weights are required. In particular $C<A$ in original
units. A positive attained threshold is strictly below $A$ by §1, a positive
unattained one by this estimate, and $A>0$ covers $C=0$.

At $S=3/5$, $j=9/10$ this bound is $7/300$. The
[rational witness](../certificates/milestone-8-6-boundary-v1.json)
$(w_1,w_2,b_1,b_2)=(9/10,-7/10,9/100,3/20)$ has both codes ++-+.
Direct integration of the clipped triangle and the zero-target atom gives
$F_1=15697/750000$, $F_2=194913189/4201750000$. At $\ell=1/40$ the
margin $A-J_\ell=372094489/252105000000>0$. Therefore
$C>1/40>7/300$ and coexistence follows. This proves existence independently
of the [positive endpoint certificate](../certificates/unequal-three-fifths-threshold.json).
The sharper enclosure and uniqueness of the off-axis orbit still use its
separate exclusion and concavity proof.

## 4. Phase and event semantics

The [event predicates](../solver/critical_graph_events.py) bind an off-axis
winner $x$ and its minimum value. A second candidate at that **same** value
is automatically a winner. Positive squared distance removes duplicate
descriptions and simultaneous sign copies. This gives the non-axis tie flag.
Coexistence instead requires that the value be $A$. Two axis orbits occur
at $I=1,m=A$ independently of the non-axis flag.

The eight corner tests retain physical order. The last four multiply
the second output corners by $a>0$. Zero receives plus, and the magnitude
test uses $a^2-t^2=a(a-c)$. For a proposed multiset of labels, distinct
existential tuples realize every entry, including repetitions. The final
universal clause excludes unlisted tuples, and conversely the full finite
list supplies the witnesses. The empty disjunction forces no off-axis winner.
An equality with the axis value includes axes, while strict inequality
excludes them. The number of axes follows from $I$. A separate nonisolation
test asks for another same-value point in every punctured neighborhood.

For either side, the code places the penalty and the nearby winning tuple
**inside** each positive-radius quantifier. Taking radii $1/n$ yields
a sequence from that side with the required label. Conversely a convergent
sequence eventually meets both bounds for any fixed radius. A change
therefore needs opposite canonical labels approaching one common winner.
A zero corner alone only establishes an interface. An exchange requires
distinct winners at the level, each approached from exactly its own side.
These conditions imply the corresponding flags and supply all witnesses
in reverse. A persistent tie, tangency or extra isolated orbit need not be
an exchange. Parameter closure similarly uses a ball in $(S,I,\ell)$.
The supplied phase predicate enforces the domain at the witness. For
relative boundaries, restrict the center to the domain too. A join at
zero uses ambient closure. Axis incidence requires the reconstructed
physical tuples because the off-axis lift divides by $\sqrt a$.

The [ray driver](../solver/complete_exact_ray_v4.py) merges the sorted exact
roots of the winner and event graphs with zero. Each refined interval lies
in one parent cell of each graph, so parent truth and phase data pull back
unchanged given the sign-invariant decompositions. Retain sections and
intervals, including intervals of true events. By §1 the first axis cell
is the positive section at $C$, or the initial interval from zero.
The [boundary contract](../solver/classification_contract.py) checks the
axis-only tail and compares left, at and right signatures. Its dimension
comparison uses pairs of labels and dimensions, so a changed label alone
can change that flag. Read the actual dimensions for a dimension claim.
A projection cut alone proves no event.

## 5. Reproduction and limits

| Checker and receipt | Verified scope |
|---|---|
| [Threshold](../experiments/check_m8_6_threshold.py) · [receipt](../certificates/milestone-8-6-threshold-v1.json) | Symbolic identities, six shortcut tests, full reduced rays at $S=1/2$, $I=(18-2\sqrt2)/405$ and its reciprocal, and the positive certificate in both orientations |
| [Predicates](../experiments/check_m8_6_predicates.py) · [receipt](../certificates/milestone-8-6-predicates-v1.json) | 12 controlled strict intervals, four invalid domains, empty relation and 29 event, phase and closure checks |
| [Boundary](../experiments/check_m8_6_boundary.py) · [receipt](../certificates/milestone-8-6-boundary-v1.json) | Independent rational trial and two synthetic refinements with a shared irrational cut and an additional event cut |

The predicate tests replace only the candidate relation with controlled
data. They compare linear quantified formulas by searching for disagreement
over the reals. Direct nonlinear solver attempts were inconclusive.
For closed events the checker distributes existential alternatives, solves
linear equalities with nonzero constant coefficients, renames copied
quantifiers and decides the remaining closed subformulas by exact real
cells. Each step preserves truth. Inconclusive attempts count as no evidence.
Synthetic cases check semantics only. They include deliberately artificial
endpoints such as $C=A$. The three replays rejected 30 false controls in
total. No unrestricted 72-chart ray benchmark or general CAD correctness
claim is made. Complex isolation and projection remain separate reviews.

From the problem directory, using Python 3.13.4, SymPy 1.14.0, python-flint
0.9.0, NumPy 2.5.5 and z3-solver 4.16.0.0, run the following in PowerShell.
No random samples or numerical acceptance tolerances are used.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
foreach ($job in @('threshold','predicates','boundary')) {
    $logs = "experiments/output/m86-" + [guid]::NewGuid().ToString("N")
    & $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B "experiments/check_m8_6_$job.py"
    if ($LASTEXITCODE -ne 0) { throw $job }
}
~~~
