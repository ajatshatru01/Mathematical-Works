# MAIS-O51 · Master theorem for the regularized two-feature model

**Milestone 8.3 · 2026-12-24 · Verified synthesis under the cited dependencies.**
The result is an exact algorithmic phase diagram for the
[archived problem](../PROBLEM.md). The proofs of the imported lemmas
and the implementation remain subject to the scheduled independent review.
The [register](milestone-8-2-theorem-register.md) distinguishes analytical
deductions, computer-assisted results, imported premises and individual
examples. No external review, novelty or full formal verification is claimed.

## Theorem

Let $p=(S,I,\lambda)\in\Omega=(0,1)\times(0,\infty)^2$. Let $X,Y$ be independent
with common law $S\delta_0+(1-S)U[0,1]$. For $s_+=\max(s,0)$ and
$\theta=(w_1,w_2,b_1,b_2)\in\mathbb R^4$, define

$$
\begin{aligned}
J_p(\theta)={}&\mathbb E[(X-(w_1^2X+w_1w_2Y+b_1)_+)^2]\\
 &+ I\mathbb E[(Y-(w_1w_2X+w_2^2Y+b_2)_+)^2]+2\lambda w_1^2w_2^2 .
\end{aligned}
$$

Write $q=1-S$, $\mu=q/2$, $v=q/3-q^2/4$, $A=\min(1,I)v$.
Thus $\mathbb E X=\mu$, $\mathbb E X^2=q/3$ and $\operatorname{Var}(X)=v$.
An axis configuration has $w_1w_2=0$. A sign orbit identifies only
simultaneous reversal of both weights, keeping both biases fixed.

**I. Attainment.** For every $p\in\Omega$ the minimum $m(p)$ is attained.
The entire set $\{J_p\le A\}$ is compact. The optimal axis value is $A$.

**II. All winners.** The finite polynomial construction in §§1–3 selects
one value $m(p)$ and exactly the set $W(p)=\arg\min J_p$. Every off-axis
winner has $w_1w_2<0$ and $b_1,b_2>0$. Equal nonzero magnitudes at a
winner require $I=1$. Let $n(p)$ count the distinct winning off-axis
sign orbits. The number of physical quadruples is

$$
\#W(p)=2\left[n(p)+\mathbf1_{\{m(p)=A\}}\left(1+\mathbf1_{\{I=1\}}\right)\right]
\le 9184 .
$$

The bound is coarse. It applies even at ties, singularities and activation
interfaces. The polynomial selection works before invoking the sign or
finiteness theorems.

**III. Disappearance.** For each fixed $S,I$ there is exactly one
$C=\lambda_c(S,I)\in[0,A]$ with the following behavior.

| Positive penalty | Minimum | Complete winning set |
|---|---|---|
| $0<\lambda<C$ | $m<A$ | Off-axis winners only |
| $\lambda=C>0$ | $m=A$ | Optimal axes and every off-axis winner selected at equality, if any |
| $\lambda>C$ | $m=A$ | Exactly the optimal axes |

Thus strict superposition means **no winning axis**. Coexistence at
disappearance is outside that regime. When $C=0$ the last row covers
the entire positive ray. Section 4 gives the exact threshold rule and
the importance cutoff for participation.

**IV. Phase diagram.** The graphs of the minimum, all winners, the
threshold and the phase and event relations in §5 are semialgebraic.
For rational or real-algebraic $p$, §6 returns exact values, physical
configurations, labels and multiplicities in finitely many exact operations.
For fixed algebraic $S,I$ it gives a finite ordered refinement of the
whole positive $\lambda$ ray, including every boundary set and any
persistent events. For arbitrary real inputs the same relations specify
the answer without assuming a finite machine encoding of the inputs.
The result need not give the smallest possible partition.

The following construction and proof specify all four conclusions.

## 1. Axes, symmetry and existence

At $w_2=0$ the second unweighted error is $v+((b_2)_+-\mu)^2$.
Its minimum requires $b_2=\mu$ uniquely since $\mu>0$. Vanishing
first error forces $(w_1^2x+b_1)_+=x$ throughout $(0,1)$ by continuity
and the positive density there. Hence $w_1^2=1,b_1=0$. Exchanging
features gives the second family. Keep exactly

$$
\mathcal A(S,I)=
\begin{cases}
\{(\pm1,0,0,\mu)\},& I<1,\\
\{(\pm1,0,0,\mu),(0,\pm1,\mu,0)\},& I=1,\\
\{(0,\pm1,\mu,0)\},& I>1.
\end{cases}
$$

At both weights zero even the best biases cost $(1+I)v>A$.
This also resolves the inactive-bias ambiguity in the local task statement.

Let $\tau$ exchange features in both the weights and the biases.
Exchangeability gives
$J_{S,I,\lambda}(\theta)=I J_{S,1/I,\lambda/I}(\tau\theta)$.
Thus for $I>1$ one may solve at $(S,1/I,\lambda/I)$, multiply
the minimum by $I$ and swap the winners and feature labels back.
At $I=1$ distinct swapped orbits must still be counted.

Define $F_S(\alpha,z,b)=\mathbb E[(X-(\alpha X+zY+b)_+)^2]$.
For $a=w_1^2,c=w_2^2,z=w_1w_2$ the two errors are
$F_1=F_S(a,z,b_1)$ and $F_2=F_S(c,z,b_2)$. In particular
$J_p=F_1+IF_2+2\lambda ac$ with $z^2=ac$.
By conditioning on $Y$, the [scalar minimum, T1](scalar-reduction-theorems.md)
bounds either error from below by

$$
 f(\alpha)=
 \begin{cases}
 v(1-\alpha)^2,&0\le\alpha\le1,\\
 q(\alpha-1)^2/[3(\alpha+1)^2],&\alpha>1 .
 \end{cases}
$$

For clarity, at fixed $Y$ the scalar shift is $s=b+zY$. When $\alpha>0$
the derivative of the conditional error with respect to $s$, divided by
two, is zero on $s\le-\alpha$, equals
$q(\alpha+s)[\alpha(\alpha-1)+(\alpha+1)s]/(2\alpha^2)$ on
$-\alpha<s<0$, and equals $s+(\alpha-1)\mu$ on $s\ge0$. Integrating
over $X$ gives these expressions. The unique minimum occurs at
$(1-\alpha)\mu$ for $\alpha\le1$ or $-\alpha(\alpha-1)/(\alpha+1)$
for $\alpha>1$. Substitution gives $f$. For $\alpha=0$ the best
constant is the mean. For $\alpha>0$ and $z\ne0$ the bound is strict
since the unique best shift cannot equal $b+zY$ almost surely.

On $J_p\le A$ both unweighted errors are at most $v$. Thus
$a,c,\lvert z\rvert\le U=(1+\rho)/(1-\rho)$, where
$\rho=\sqrt{3v/q}<1$. A bias $\le-2U$ kills that output everywhere,
costing $q/3>v$. The origin atom gives $S^2(b_i)_+^2\le v$.
The loss is continuous by local domination on bounded inputs. The
sublevel is therefore compact and contains $\mathcal A$. Its minimum
is global. This proves I and gives a common box for all $\lambda>0$
at fixed $S,I$. Global coercivity would be false along $(0,0,-k,-k)$.
See the [source reconciliation](milestone-8-1-reconciliation.md).

## 2. Make the candidate relation explicit

For off-axis points use $x=(\sigma,a,t,b_1,b_2)$ with
$\sigma\in\{-1,1\}$, $a,t>0$, $t=\lvert z\rvert$, $c=t^2/a$ and $z=\sigma t$.
The representative with $w_1>0$ is
$\Phi(x)=(\sqrt a,\sigma t/\sqrt a,b_1,b_2)$. This is a smooth
coordinate chart for each sign. No division by a vanishing weight occurs.

Put $T_j(s)=(s_+)^j$. The squared prediction moment for $\alpha>0,z\ne0$ is

$$
\begin{aligned}
 M(\alpha,z,b)={}& S^2T_2(b)
 +\frac{Sq}{3\alpha}[T_3(b+\alpha)-T_3(b)]\\
 &+\frac{Sq}{3z}[T_3(b+z)-T_3(b)]\\
 &+\frac{q^2}{12\alpha z}
 [T_4(b+\alpha+z)-T_4(b+\alpha)-T_4(b+z)+T_4(b)] .
\end{aligned}
$$

These four terms integrate over the atom, the two edges and the square.
The derivative at fixed $z,b$ is twice the target-prediction cross moment.
Consequently $F_S=q/3+M-\partial_\alpha M$. Differentiate **before**
substituting either signal. The resulting expression is continuously
differentiable across the corners. In particular the origin term is
independent of $\alpha$, and the other truncated powers remaining after
differentiation have degree at least two. See [B3](directive-foundations-2026-11-28.md).

Use corner order $(b,b+\alpha,b+z,b+\alpha+z)$.
For each output choose one code from the row for its common sign.
A plus imposes a nonnegative argument and retains the power. A minus
imposes a nonpositive argument and replaces the power by zero.

| Sign | Closed codes |
|---|---|
| positive | `----` `---+` `--++` `-+-+` `-+++` `++++` |
| negative | `----` `-+--` `-+-+` `++--` `++-+` `++++` |

Indeed, for positive $z$ the first corner is smallest and the fourth
largest. For negative $z$ the third is smallest and the second largest.
Either order of the middle two is possible. Closed inequalities cover
coincident corners. Multiply second-output inequalities by $a>0$.

For each of the $2\cdot6^2=72$ choices form the polynomials using

$$
\begin{aligned}
H&=F_S(a,\sigma t,b_1)+I F_S(t^2/a,\sigma t,b_2)+2\lambda t^2,\\
D&=12a^3t^5,\qquad N=DH .
\end{aligned}
$$

Let $\mathcal C_p(x,u)$ be the union of the charts with their domains,
corner inequalities and equations

$$
aN_a-3N=0,\quad tN_t-5N=0,\quad
N_{b_1}=N_{b_2}=0,\quad N-uD=0 .
$$

The first four equations are the vanishing derivatives of $H$ after
multiplication by positive factors. The last records its value.
The [symbolic comparison](../certificates/completeness-model-correspondence-v1.json)
covers all 12 scalar extensions, eight signed corner checks and 72 systems.
At a seam the original chart is still open in $a,t,b_1,b_2$ and the
first derivatives match. Every off-axis winner therefore belongs to
this union, even when several corners vanish simultaneously. Every
retained root gives an actual configuration with the stated loss.

## 3. Select the value and recover the entire winning set

Select the unique real $u$ satisfying

$$
\begin{aligned}
 &u\le A,\\
 &(u=A)\ \lor\ (\exists x\ \mathcal C_p(x,u)),\\
 &\neg\exists y,h\ [\mathcal C_p(y,h)\land h<u].
\end{aligned}
$$

Every admissible value in the second line is attained. A minimum exists
by §1 and satisfies the three lines by §2. A larger answer would either
exceed the axis value or miss a cheaper off-axis minimizer. Thus $u=m(p)$.
There is no test of local optimality hidden in this argument.

Set $R_p=\{x:\mathcal C_p(x,m(p))\}$, taking a set union across all codes.
Return $\Phi(x)$ and its simultaneous weight reversal for every $x\in R_p$.
Add $\mathcal A$ exactly if $m=A$. The inverse recovers $a,t,\sigma$
and both biases uniquely from either sign representative. In particular
two chamber descriptions of a seam point count only once.

**Why the count is finite.** The preceding inverse and comparison already
recover the complete set. The following strengthening uses the additional
results in the register.

1. At any off-axis winner $F_1+F_2<v$ because the penalty is positive.
   The [sign proof](milestone-4-sign-exclusion.md) with the
   [corrected lower-region identity](milestone-8-2-lemmas.md) and
   [transfer to unequal importances](milestone-5-unequal-participation.md)
   excludes $z>0$. The [bias theorem](opposite-global-bias-positivity.md)
   gives strict positivity. At equal magnitudes the unique opposite-sign
   optimal biases coincide. Variation at fixed $t$ forces $(1-I)F_\alpha=0$,
   and $F_\alpha<0$ by [signal stationarity](unequal-importance-antipodal-exclusion.md).
2. Order by magnitude. The [ordered chart proof](algorithmic-coverage-audit.md)
   gives a common strong output and a mixed, common or affine weak output.
   The [finite-fiber theorem](finite-minimizing-fibers.md) proves that the
   complex moment equations at the selected value have finite ratio
   projection and finite remaining fibers at every physical positive ratio.
   It treats the affine case separately. This establishes complex isolation
   locally at each physical root after denominators are cleared.
3. Only now apply the affine Bézout bound on isolated roots.
   The [degree products](../certificates/fiber-equation-audit-v1.json)
   are $4\cdot7\cdot8\cdot7=1568$, $4\cdot4\cdot4\cdot6=384$
   and $7^3=343$. Two orientations, two signs and at most four axes
   give $4+4(1568+384+343)=9184$. This counts possible extraneous
   roots conservatively. Actual multiplicity uses the distinct set $R_p$.

This proves II. The [singular seam example](singular-interface-winner.md)
has an isolated winning orbit despite a Hessian kernel. No assumption of
simple stationary roots, nonsingular Hessians or finitely many losing
stationary points enters the selection.

## 4. Locate disappearance and the participation cutoff

Normalize $I\le1$ temporarily by §1. Put $a_0=\min(a,1)$,
$c_0=\min(c,1)$. For $\lambda\ge Iv$ the scalar bound gives

$$
\begin{aligned}
J_p &\ge v[(1-a_0)^2+I(1-c_0)^2+2Ia_0c_0]\\
    &=Iv+v[(1-a_0-Ic_0)^2+I(1-I)c_0^2].
\end{aligned}
$$

The first inequality is strict off the axes. Undoing the swap gives
the [axis-only tail](scalar-reduction-theorems.md) $\lambda\ge A$
for all $I>0$.

For fixed $S,I$ let $B(\ell)$ mean
$\ell>0$ and $\exists x,u\,[\mathcal C_{S,I,\ell}(x,u)\land u<A]$.
By §§1–3 this is equivalent to $m(S,I,\ell)<A$. At an off-axis point
the loss has slope $2t^2>0$ in the penalty. Any strict improvement
survives at smaller positive penalties and at sufficiently close larger
ones. The improvement set is therefore $(0,C)$ for a unique $C\in[0,A]$,
with $C=0$ for the empty set. A non-axis tie strictly above $C$ would
give a strict improvement between $C$ and that tie.

**Exact selection.** Choose the unique $d\in[0,A]$ satisfying

$$
(\forall \ell>d\ \neg B(\ell))\quad\land\quad
\left[d=0\ \lor\
\forall\varepsilon>0\ \exists\ell\ (d-\varepsilon<\ell<d\land B(\ell))\right].
$$

This yields $C$. Equivalently, on the ordered ray of §6 take the first
positive section on which an axis wins, or zero if axes win throughout.
Swap duality gives $\lambda_c(S,I)=I\lambda_c(S,1/I)$.

**The boundary fiber.** Write $L_0=F_1+IF_2$ for reconstruction at a
fixed tuple. At $t>0$ its tie penalty is $(A-L_0)/(2t^2)$. Thus

$$
 C=\max\left(0,\sup_{\theta:\,t>0}\frac{A-L_0}{2t^2}\right).
$$

When $C>0$, all off-axis maximizers attaining $C$ are exactly the
off-axis co-winners there. If one has interference magnitude $t_*>0$,
each winner at $\lambda<C$ has $t\ge t_*$ by adding the two optimality
inequalities at $\lambda$ and $C$. If none exists, the distance of all
winners to $\mathcal A$ tends to zero as $\lambda\uparrow C$.
Indeed the common box in §1 gives convergent subsequences, and every limit
wins at $C$ by comparison with each fixed competitor. This proves III
including disappearance without coexistence.

**Participation.** For $j=\min(I,1/I)$ use the normalized feature order.
In that order define

$$
 I_*(S)=\inf_{\theta:\,t>0,\ F_2<v}\frac{F_1}{v-F_2}.
$$

A strict improvement over $jv$ at some positive penalty is possible
exactly when $F_1<j(v-F_2)$ for some such tuple. Hence $C>0$ iff
$j>I_*(S)$, with equality giving $C=0$. The
[paired-input lower bound](milestone-5-unequal-participation.md) and
[clipped trial](milestone-8-2-lemmas.md) give

$$
 0<\min\left\{\frac14,\frac{q^2}{54v}\left(1-\frac{\sqrt2}{9}\right)\right\}
 \le I_*(S)<1,\qquad
 \lambda_c(S,1)\ge qS^4(1/3+q/4).
$$

The trial uses weights $(1,-1)/\sqrt2$ and both biases $\mu$.
Its total reconstruction is $v-qS^4/6-q^2S^4/8$ at equal importance,
and its penalty is $\lambda/2$. These inequalities witness participation.
The exact cutoff can be selected as the last $j\in(0,1]$ with $C(S,j)=0$.
No classification of minimizers at zero penalty is needed.

## 5. Label phases and distinguish physical events

For each off-axis orbit record the two physical corner vectors of §2 by
sign, keeping exact zeros. For reporting a chamber assign zero to plus.
Use $\operatorname{sign}(a^2-t^2)=\operatorname{sign}(a-c)$ for magnitude
order. Keep the original feature identities. Record axis membership by
the actual families in §1. An orbit tie occurs if $n\ge2$, or $n\ge1$
and $m=A$, or $m=A$ and $I=1$. The solver's non-axis tie flag tests
only the first condition. Reversal alone gives no tie between orbits.

**Full parameter sets.** For any proposed list of $k$ off-axis labels
allow repeats, choose $k$ pairwise distinct $x_i\in R_p$ with those labels
and require $\forall y\in R_p\ \bigvee_i y=x_i$. For $k=0$ this means
$R_p$ is empty. Include the axis tests. By II at most 4592 off-axis
orbits need be considered. This defines parameter sets for complete
patterns. For such a set $P$ its relative boundary is

$$
 \overline P^{\,\Omega}\ \cap\ \overline{\Omega\setminus P}^{\,\Omega}.
$$

Membership in a closure asks for an admissible parameter in the set within
every positive radius. Apply this also to event sets and to incidence of
the winning graphs of adjacent cells. For incidence with axes take
limits of the **physical quadruples** after reconstruction. The formula
for $\Phi$ need not extend to $a=0$. Keep the graphs themselves to
distinguish exchanges with unchanged labels. To study a join at $\lambda=0$,
take closure from within $\Omega$ in the ambient space. Only positive
penalties enter the winner test.

**Penalty events.** At fixed $S,I,\lambda$ let $L_s(x)$ for $s=\pm1$
denote the one-sided relation

$$
 \forall\varepsilon>0\ \exists\ell>0,\ y\in R_{S,I,\ell}:
 \quad 0<s(\ell-\lambda)<\varepsilon,\qquad
 \|y-x\|^2<\varepsilon^2 .
$$

For a specified corner and sign insert its canonical label test on $y$
inside the existential quantifier. The following tests concern off-axis
orbits at the selected value.

- An **interface** has a zero corner. An **activation change** has a common
  winning limit $x\in R_p$ with different one-sided labels for that corner.
- An **exchange** has distinct $x,y\in R_p$ with
  $L_-(x)\land\neg L_+(x)$ and $L_+(y)\land\neg L_-(y)$.
- **Coexistence** is $m=A$ and $R_p\ne\varnothing$. The transition from
  off-axis winners to axes is governed by §4 even if $R_p$ is empty there.

These [predicates](../solver/critical_graph_events.py) may overlap.
Retain the entire winning set on every boundary and both neighboring
intervals, with labels and multiplicities. This also detects a change of
count when no exchange or activation flag fires. Events valid on whole
intervals are retained. A projection cut alone establishes no physical event.

## 6. Finite exact selection and proof of IV

Specify each algebraic input by a rational or by an integer polynomial
and an ordered distinct-real-root index. For the latter one may equivalently
add the polynomial equation and a rational isolating interval as a fixed
prefix. The procedure assumes exact polynomial arithmetic, algebraic
root isolation, comparison and sign determination, with unbounded resources.

1. **Form the graph.** Use the 72 systems of §2, the comparison of §3
   and the separate axis equations. For the off-axis graph retain
   $(u,\sigma,a,t,b_1,b_2)$ as output coordinates. Include corner
   polynomials, magnitude order, axis and domain tests as cuts. Physical
   square roots are recovered with their positive-root condition.
2. **Project.** Order the free parameters first, then the desired outputs,
   then fresh quantified variables in prefix order. Clear only denominators
   of known sign. Descend from the last variable, retaining coefficients,
   principal subresultant coefficients with derivatives, and pairwise
   principal subresultants for all possible specialized leading degrees.
   Factorization may refine the sign partition. Evaluate original atomic
   formulas with their own coefficients.
3. **Lift.** Over each connected parent, specialize before deciding the
   degree. A polynomial nullified on the parent contributes no root cuts
   and has sign zero there. Otherwise lift the sorted distinct real roots
   as sections and every intervening sector, including unbounded ones.
   The [projection hypotheses and delineability argument](algorithmic-coverage-audit.md)
   fix root counts and coincidences on the parent. Induction gives
   sign-invariant cells. Evaluate quantifiers from the inside out by
   disjunction or conjunction over the complete next stack.
4. **Read the answer.** At a point, take the unique value section and
   all winning roots. Over fixed $S,I$, retain $\lambda$ as the first
   varying coordinate. Merge the value and winner graph cuts with the
   roots of each event predicate by exact algebraic order, including
   zero as the lower endpoint. Keep all positive sections and open
   sectors. Store each output by its polynomial tower, root indices
   and parent choices. A single sample cannot describe a varying branch.
   Apply §4 to this refinement.

There are finitely many variables, degrees and polynomial inputs and
finitely many choices at each projection and lifting stage. The
[decision audit, §§6–8](end-to-end-completeness-audit.md) details
specialization, fresh variables and exact truth evaluation. Over arbitrary
real inputs, the graph and predicates above are first-order formulas
over the reals, hence semialgebraic by real closed field elimination.
For algebraic inputs the finite construction resolves those formulas.
This proves IV under the stated imported premises.

**Separate implementation route.** The [direct graph](../solver/critical_minimizer_graph.py)
supplies the specification. The [ray driver](../solver/complete_exact_ray_v4.py)
can first use the proved small-importance axis region. The
[point selector](../solver/mais_classify_v3.py) can instead use six ordered
charts with [inverse stationarity identities](inverse-event-transport.md).
Here strict critical-value descent terminates because each smooth extension
has finitely many connected semialgebraic critical cells and zero derivative
along their piecewise smooth paths. This argument about *values* is
independent of the complex isolation argument about *winning points*.
The unrestricted anchor benchmark remains unrun. No useful general
resource bound follows from finiteness.

## 7. Worked outputs and evidence

### A point with one off-axis orbit

For $p=(1/2,1,1/100)$, define

$$
\begin{aligned}
 U(h)&=-25h^4+200h^3+750h^2+400h+137,\\
 V(h)&=25h^4-100h^3+150h^2+500h+275,\\
 P(h)&=25h^7-300h^6-525h^5+1750h^4+201h^3+672h^2+1303h-270.
\end{aligned}
$$

Take the unique root of $P$ in $(18/100,19/100)$ and set
$r=V(h)/(2U(h))$, $b=rh$. Then

$$
 W(p)=\{(\sqrt r,-\sqrt r,b,b),(-\sqrt r,\sqrt r,b,b)\},
 \qquad m(p)=\frac13-\frac{V(h)^2}{2400U(h)}<\frac5{48}.
$$

Indeed $0<h<1$ gives two common chambers. In this symmetric family
the objective reduces to $1/3+(U(h)r^2-V(h)r)/600$.
Eliminating scale leaves the equation $2UV'-U'V=-100P=0$.
The [assembly check](../experiments/check_m8_3_master.py) isolates the
root, verifies the signs and identifies the resulting $r,b$ with the
[earlier algebraic witness](../certificates/symmetric-half-1-001.json)
by exact polynomial remainders and rational isolation.
The [full-network proof](milestone-1-independent-proof.md) and
[global replay](../certificates/target-milestone1-replay.json) exclude
every other orbit. The symmetric calculation alone only verifies the
candidate and its loss.

### Boundary cases

| Parameters | Output and evidence |
|---|---|
| $S=3/5,\ I=1/50$ | The [assembled axis ray](../certificates/completeness-assembled-ray-v1.json) has $C=0$, value $7/3750$ and two configurations for every positive penalty. |
| $S=1/2,\ I=1,\ \lambda=5/48$ | Equality in the axis-only tail of §4 gives four configurations and no off-axis winner. |
| $S=3/5,\ I=9/10$ | The [independent whole-ray proof](milestone-6-unequal-three-fifths-ray.md) has counts 2, 4, 2 below, at and above the [algebraic threshold](../certificates/unequal-three-fifths-threshold.json). At equality a single off-axis orbit and one axis orbit coexist. |
| $S=3/10,\ I=99999/100000$ | The [exchange](../certificates/unified-low-exchange-v1.json) has two common/common orbits. The [activation](../certificates/unified-activation-v1.json) has one orbit with affine weak output. The [full ray](../certificates/unequal-low-complete-ray-v6.json) ends at continuous disappearance. |

The [M7 audit](milestone-7-export-audit.md) records the global comparison
scope. These cases test different clauses of the theorem. General
exhaustiveness comes from §§1–6.

## 8. Source map and review status

The following map uses identifiers in the
[dependency graph](../certificates/milestone-8-2-dependencies-v1.json).
The rule numbers refer to the [earlier theorem](final-classification-theorem.md).
The [Milestone 7 addendum](milestone-7-completion.md) strengthens the
generic winning-set description to finite multiplicities.

| Requirement | Sections | Register entries |
|---|---|---|
| Task 1 · Existence | §1 | TASK1 EXIST |
| Task 2 · Classification | §§1–3, 6 | TASK2 POINT COUNT BOUND EQUAL |
| Task 3 · Phase boundaries and disappearance | §§4–6 | TASK3 EVENTS RAY CUT PARTICIPATE |
| Rule 1 · Candidate coverage | §2 | CHART MOMENT |
| Rule 2 · Minimum selection | §3 | MIN |
| Rule 3 · Physical recovery | §3 | RECOVER AXIS SIGN BIAS |
| Rule 4 · Labels and multiplicities | §§3, 5 | COUNT LABEL FINITE ISOLATE |
| Rule 5 · Events and ordering | §§5–6 | EVENTS RAY DECIDE |
| Rule 6 · Threshold | §4 | CUT LIMIT TAIL TRIAL |
| Rule 7 · Feature swap | §§1, 4 | LAW |

**Reproduction.** From the problem directory run
`python -B experiments/check_m8_3_master.py`.
The [assembly record](../certificates/milestone-8-3-assembly-v1.json)
binds the statement, source map, evidence and exact checks. The original
run used Python 3.13.4 and SymPy 1.14.0 with exact arithmetic. It checked
the two scalar branches in §1, the example in §7, selected boundary
records and six negative controls. The chart check compares both code
lists with the generator. The earlier polynomial and global exclusion
proofs retain their own verification scope.

**Still to audit.** The subsequent reviews cover candidate coverage,
the original-to-inverse map, selection and counting, event quantifiers,
threshold endpoints, complex isolation, singular cases and imported
projection hypotheses. The unrestricted anchor comparison remains optional.
This assembly leaves release and publication decisions open.
