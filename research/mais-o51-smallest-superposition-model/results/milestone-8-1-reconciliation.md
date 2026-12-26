# Milestone 8.1 — Reconciliation with the original MAIS-O51 problem

**2026-12-24 · Verified at the statement-comparison scope.** The
[archived question and its three tasks](../PROBLEM.md) match the objective
and outputs of the [classification theorem](final-classification-theorem.md)
with the [Milestone 7 addendum](milestone-7-completion.md), subject to the
corrections below. The comparison uses revision
`6691d129fc1c359283b87c1b1899e34df1309688`.
The quoted question asks for the complete global minimizer phase diagram
and disappearance threshold. The local formalization specifies the meaning
of superposition. The adopted answer format is exact algorithmic classification.
Acceptance of that format by the problem authors is unverified.

## 1. The same optimization problem

For **every** $p=(S,I,\lambda)\in(0,1)\times(0,\infty)^2$, minimize over
**all** $(w_1,w_2,b_1,b_2)\in\mathbb R^4$. Write $r_+=\max(r,0)$,
$q=1-S$, $\mu=q/2$, $v=q/3-\mu^2>0$, $a=w_1^2$, $c=w_2^2$, $z=w_1w_2$.
Use independent $X,Y$ with common law $S\delta_0+q\,U[0,1]$. Define
$F_S(\alpha,z,b)=\mathbb E[(X-(\alpha X+zY+b)_+)^2]$.

| Source term | Verified correspondence |
|---|---|
| Input law | The product law gives mass $S^2$ at the origin, $Sq$ on each uniform edge and $q^2$ on the square. The first two raw moments of each input are $q/2,q/3$. |
| First target $X$ | The preactivation is $aX+zY+b_1$. Its squared residual contributes $F_S(a,z,b_1)$. |
| Second target $Y$ | The preactivation is $zX+cY+b_2$. Exchangeability of the inputs gives $I F_S(c,z,b_2)$. Only this entire squared error carries $I$. |
| Joint expectation | Linearity splits the sum. Independence of the two errors is unnecessary. |
| Regularizer | $2\lambda w_1^2w_2^2=2\lambda ac=2\lambda z^2$. No bias penalty occurs. |
| Off-axis coordinates | $t=\lvert z\rvert>0$, $\sigma=\operatorname{sign}(z)$, $a>0$, $c=t^2/a$. The biases remain free. Both signs enter the exhaustive relation. |
| Symmetries | Simultaneous weight reversal fixes both predictions. Swapping both weights and biases sends $(I,\lambda)$ to $(1/I,\lambda/I)$ and multiplies the resulting loss by $I$ to recover the original. |

In particular, on all of $\mathbb R^4$ the original objective is
$J=F_S(a,z,b_1)+I F_S(c,z,b_2)+2\lambda ac$. Write $m(p)=\inf J$.
Off the axes the same objective becomes
$$
H=F_S(a,\sigma t,b_1)+I F_S(t^2/a,\sigma t,b_2)+2\lambda t^2 .
$$
For $M=\mathbb E[(\alpha X+zY+b)_+^2]$, bounded inputs and the continuous
derivative of the squared positive part give
$\partial_\alpha M=2\mathbb E[X(\alpha X+zY+b)_+]$ at fixed $z,b$.
Thus $F_S=q/3+M-\partial_\alpha M$. Differentiate before substituting
$t^2/a$. The [moment derivation, B3](directive-foundations-2026-11-28.md)
and [symbolic record](../certificates/completeness-model-correspondence-v1.json)
support theorem rule 1. The rational expressions are used only off the axes.

## 2. Task 1 — existence and escaping sequences

**Verified.** Write $A=\min(1,I)v$. The axis tuples below attain $A$.
The entire sublevel $K=\{J\le A\}$ is compact for each fixed admissible
triple. Here is a direct argument that does not presume an optimizer.

Both unweighted errors on $K$ are at most $v$, since $A\le v$ and
$A/I\le v$. By [the scalar bound, T1](scalar-reduction-theorems.md),
either squared weight $\alpha>1$ satisfies
$$
\frac q3\left(\frac{\alpha-1}{\alpha+1}\right)^2\le v .
$$
Hence both squared weights are at most $U=(1+\rho)/(1-\rho)$, with
$\rho=\sqrt{3v/q}<1$. This also bounds $\lvert z\rvert$ by $U$.
A bias at most $-2U$ kills its output everywhere, costing $q/3>v$.
At the joint atom, each error bounds $S^2(b_i)_+^2$ from above, so
$b_i\le\sqrt v/S$. The loss is continuous by bounded convergence on
bounded parameter neighborhoods. Thus $K$ is closed, bounded and nonempty.
Its minimum is global since all points outside it cost more than $A$.
This handles a diverging weight even when the cross product stays bounded.

**Disproved if read literally.** Global coercivity in the acceptance
criteria fails. At $(0,0,-n,-n)$ the loss stays $(1+I)q/3$ for every
positive integer $n$. Use attainment on $K$ in the master statement.
The [earlier optimizer bounds, B1](directive-foundations-2026-11-28.md)
are consistent with this argument.

## 3. Task 2 — all physical minimizers

**Verified axis correction.** At $w_2=0$ the second error is
$v+((b_2)_+-\mu)^2$. Its minimum requires $b_2=\mu>0$ uniquely.
Zero first error forces $(w_1^2 x+b_1)_+=x$ throughout $(0,1)$ by
continuity and the positive uniform component. Thus $w_1^2=1,b_1=0$.
Swapping gives the other axis. The non-uniqueness parenthesis in local
task 2 is **disproved** for minimizing axes. At $S=1/2,I=1$ the loss
at $(1,0,0,1/4)$ is $5/48$, while any $b_2\le0$ gives $1/6$.
At both weights zero, $(1+I)v$ is the **bias-minimized** value only,
attained at $b_1=b_2=\mu$. It strictly exceeds $A$.

| Importance | Optimal axis tuples in source order | Axis value |
|---|---|---|
| $I<1$ | $(\pm1,0,0,\mu)$ | $Iv$ |
| $I=1$ | $(\pm1,0,0,\mu)$ and $(0,\pm1,\mu,0)$ | $v$ |
| $I>1$ | $(0,\pm1,\mu,0)$ | $v$ |

**Verified correspondence to rules 1–4 and 7.** Include these axes exactly
when the selected minimum $m(p)=A$. Each non-axis solution at $m(p)$
returns $(\sqrt a,\sigma t/\sqrt a,b_1,b_2)$ and its simultaneous reversal.
Their inverse recovers a single $(\sigma,a,t,b_1,b_2)$. Duplicate chamber
roots count once. Feature swaps at $I=1$ are still distinct when they
give distinct sign orbits.

The [coverage argument, sections 1–4](end-to-end-completeness-audit.md)
uses six closed codes per output for each sign, hence $2\cdot6^2=72$
systems. First derivatives agree at interfaces, including simultaneous
zero corners. Clearing $12a^3t^5>0$ excludes no off-axis point. Every
winner is therefore an axis optimum or a feasible stationary candidate.
Conversely, every candidate is feasible with its stated loss. Choosing
the least of their values and $A$, then recovering **all** points at
that value, gives exactly the original argmin.

[Sign and bias reduction](milestone-5-unequal-participation.md) further
restricts non-axis winners to $z<0$ and positive biases.
[Milestone 7 finiteness](finite-minimizing-fibers.md) bounds the full
minimizing set by 9,184 quadruples including signs. This supersedes the
generic continuum contingency for this model. A [singular isolated
winner](singular-interface-winner.md) is compatible with finiteness.
These are inherited results, with their dependencies still to be audited.

## 4. Task 3 — superposition, disappearance and internal boundaries

**Verified definition and endpoint logic.** For fixed $S,I$, an axis
wins exactly when $m=A$. The requested superposition set is therefore
$B=\{\lambda>0:m<A\}$. Put $C=\lambda_c(S,I)=\sup B$, with
$\sup\varnothing=0$ by convention. [T3](scalar-reduction-theorems.md)
gives $C\le A$. Each non-axis loss has strictly positive slope $2t^2$
in $\lambda$. Strict improvement persists at smaller positive penalties
and locally at slightly larger penalties by keeping the same witness.
Thus $B=(0,C)$, also when empty.

| Penalty | Required output |
|---|---|
| $0<\lambda<C$ | Every winner is non-axis. |
| $\lambda=C>0$ | All optimal axes win. Return every non-axis co-winner too. Even coexistence lies outside the strict superposition regime. |
| $\lambda>C$, including all positive penalties if $C=0$ | Only the optimal axes win. A non-axis tie here would beat $A$ at an intermediate penalty above $C$. |

The [threshold predicate](../solver/critical_minimizer_graph.py) allows
a witness at or below a proposed positive upper bound. Equality cannot
occur because strict improvement persists to its right. This agrees with
approach strictly from below in rule 6 and with the [finite root
rule](milestone-5-finite-threshold.md). Participation means $C>0$.
Restore $C(S,I)=I C(S,1/I)$ under feature swapping.

**Verified boundary specification, rules 4–7.** Retain the full winning
set on intervals and at events. Use both physical corner vectors, zero
flags, and the sign of $a^2-t^2=a(a-c)$ for magnitude ordering.
A zero corner has canonical label $+$ and marks an interface. Calling
it an activation change also requires different one-sided labels at a
common limiting winner. An exchange requires distinct left-only and
right-only limiting winners. Keep persistent events and changes of
multiplicity even when neither flag fires.

The [event implementation](../solver/critical_graph_events.py) uses
the flag `tie` for **distinct non-axis orbits**. A complete account of ties
also includes axis/non-axis coexistence and the two axis orbits at
$I=1$ when $m=A$. Sign reversal alone never creates a phase transition.
For example, at $S=1/2,I=1,\lambda=1$, T3 gives four axis configurations
and no non-axis tie. Equivalently, if $N$ is the number of distinct
winning non-axis orbits, the total number of physical quadruples is
$2[N+\mathbf{1}_{m=A}(1+\mathbf{1}_{I=1})]$.

For a full parameter pattern, specify distinct
orbits with their labels, require universal exhaustion, and include
axis membership and the importance ordering. The relative boundary
of its parameter set $P$ in the admissible domain $\Omega$ is
$\overline P^{\,\Omega}\cap\overline{\Omega\setminus P}^{\,\Omega}$.
Retain the graph and one-sided limits for exchanges even when labels
agree. An algebraic subdivision alone does not prove a physical change.

## 5. Acceptance and evidence

| Requirement | Disposition |
|---|---|
| Attainment | Verified in section 2 with the explicit scope correction. |
| Exhaustive classification | Mapped to the full candidate union, exact comparison and physical inverse in section 3. |
| Algebraic-implicit phase diagram | Rules 5–7 give semialgebraic relations for arbitrary real inputs. Rational or real-algebraic triples admit finite exact selection. Fixed algebraic $S,I$ admit an ordered refinement of the entire positive penalty ray under the stated exact-arithmetic assumptions. |
| Boundary evidence | The [M7 replay](milestone-7-export-audit.md) includes four configurations at exchange and two at activation on the low ray, plus equal-importance and disappearance cases. This evidence is inherited. |
| Limits | The theorem covers every interior triple, with no uniform bound as $S$ approaches an endpoint assumed here. Arbitrarily small or large positive $I$ are covered by the same formulas and swap. The $\lambda=0$ join concerns closure only. Endpoint optimizers and a full asymptotic classification are outside the quoted task. |

**Fresh exact checks.** Run from the problem directory with Python 3.13.4
and SymPy 1.14.0.

~~~powershell
python -B experiments/check_m8_1_objective.py
python -B -X int_max_str_digits=0 experiments/check_m7_completion.py
~~~

The [first check](../experiments/check_m8_1_objective.py) integrates the
original residual independently of the chamber formulas. At fixed other
input, split at the ReLU knot and integrate the quadratic pieces. The
conditional integral is piecewise cubic in the other input because the
moving endpoint is affine. Split where the knot meets 0 or 1. Simpson's
rule is exact on each piece and each atom is added separately.
At $(S,I,\lambda)=(1/3,5/3,2/7)$, $(1,-2,1/2,1/3)$ gives
$7708325/1469664$. All 142 comparisons passed, covering 12 strict
scalar codes and eight signed corner positions, with reversal and swap.
Omitting the atom, halving the penalty and failing to rescale the swapped
penalty were rejected. Arithmetic is exact and deterministic. The check
also matches the three source hashes in the earlier symbolic record.
These finite checks test correspondence only. The second command validates
the frozen receipt and completion evidence without rerunning the 109 jobs.

**Next obligation, 8.2.** Trace the dependencies of the imported results,
including T1/T3, sign and bias reduction, isolation before the degree bound,
and exact projection and lifting. Preserve these axis, tie and endpoint
conventions in the master theorem. No full proof audit, practical runtime
guarantee, novelty assessment or release decision follows from 8.1.
