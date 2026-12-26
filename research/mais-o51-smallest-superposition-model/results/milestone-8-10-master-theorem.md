# MAIS-O51 · Global minimizers and disappearance of superposition

**Final theorem assembly · Milestone 8.10 · 2026-12-24**

**Status.** Verified under the mathematical and arithmetic assumptions in
§§3 and 6. The answer to the [original problem](../PROBLEM.md) is an exact
algebraic-implicit phase diagram. It specifies every global minimizer,
including all ties, and the unique disappearance threshold for each
sparsity and importance pair. The proof combines analytic arguments, finite polynomial
constructions and computer-assisted lemmas. Section 8 identifies these
dependencies and the limits of verification.

**How to use the result.** For a single parameter triple, generate the
systems in §2 and compare their values with the axes by §3. For a fixed
sparsity and importance, use the cut in §4 or the ordered ray in §6.
For a region of parameter space, §§5–6 define the full phase sets, their
relative boundaries and the winning graphs on both sides. Section 7 gives
worked cases with their independent global evidence.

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
\le1284 .
$$

In fact $n(p)\le640$. Both bounds include singularities, activation
interfaces and ties. Sharpness is unverified. The value comparison and
winner recovery precede the proof of these bounds.

**III. Disappearance.** For each fixed $S,I$ there is exactly one
$C=\lambda_c(S,I)\in[0,A)$ with the following behavior.

| Positive penalty | Minimum | Complete winning set |
|---|---|---|
| $0<\lambda<C$ | $m<A$ | Off-axis winners only |
| $\lambda=C>0$ | $m=A$ | Optimal axes and every off-axis winner selected at equality, if any |
| $\lambda>C$ | $m=A$ | Exactly the optimal axes |

Thus strict superposition means **no winning axis**. Coexistence at
disappearance is outside that regime. When $C=0$ the last row covers
the entire positive ray. Section 4 gives the exact threshold rule and
the importance cutoff for participation. In normalized order put
$j=\min(I,1/I)$ and $M=\max(1,I)$. Then $C(S,I)=M C(S,j)$.
If $C(S,j)>0$ and only axes win at equality, then
$C(S,j)\le(j-q)v/2$.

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
The [source comparison](milestone-8-1-reconciliation.md) and the
[coverage audit](milestone-8-4-coverage-audit.md) also check the
conditional loss, the uniform bounds and the axis conventions.

## 2. Make the candidate relation explicit

For off-axis points use $x=(\sigma,a,t,b_1,b_2)$ with
$\sigma\in\{-1,1\}$, $a,t>0$, $t=\lvert z\rvert$, $c=t^2/a$ and $z=\sigma t$.
The representative with $w_1>0$ is
$\Phi(x)=(\sqrt a,\sigma t/\sqrt a,b_1,b_2)$. This is a smooth
coordinate chart for each sign. No division by a vanishing weight occurs.

Put $T_j(s)=(s_+)^j$. In this section $M$ denotes a moment.
The squared prediction moment for $\alpha>0,z\ne0$ is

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
The [coverage proof](milestone-8-4-coverage-audit.md) independently
integrates the conditional errors and checks the closed charts, including
the simultaneous vanishing of two corners. The [symbolic comparison](../certificates/completeness-model-correspondence-v1.json)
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

### 3.1. Reduction of the winning set

The [selection audit](milestone-8-5-selection-audit.md) justifies the
following reductions. They are used only after selecting the global value.

1. For an off-axis winner,
   $F_1+F_2\le(F_1+IF_2)/\min(1,I)<v$ because the penalty is positive.
   Both biases minimize their individual errors. The
   [positive-sign exclusion](milestone-4-sign-exclusion.md) uses this
   unweighted budget, the [corrected lower-region identity](milestone-8-2-lemmas.md)
   and the [unequal-importance argument](milestone-5-unequal-participation.md).
   The required barrier is $F_S(\alpha,\beta,b)>v$ for $\alpha,\beta>0$
   and $b\le-\alpha$. The printed identity in T38 item 2 misses a factor
   of $q$. Only the corrected proof is used. The resulting improvement
   changes the sign of one weight and adjusts the biases, excluding $z>0$.
2. Write each error as a function of its own signal $\alpha_i=w_i^2$,
   $t=-z>0$ and its bias. With $j_1=1,j_2=I$, stationarity under
   logarithmic variation of the magnitude of weight $i$ gives
   $2j_i\alpha_iF_{i,\alpha}+t(F_{1,t}+IF_{2,t})+4\lambda t^2=0$.
   The [conditional monotonicity lemma](scalar-reduction-theorems.md)
   gives $F_{i,t}>0$ at the live optimal biases. Hence
   $F_{i,\alpha}<0$ and $2\alpha_i F_{i,\alpha}+tF_{i,t}<0$.
   The [bias factorizations](opposite-global-bias-positivity.md)
   exclude $b_i\le0$. At equal magnitudes the unique optimal biases
   coincide. Variation at fixed $t$ gives $(1-I)F_\alpha=0$, forcing
   $I=1$ by [signal stationarity](unequal-importance-antipodal-exclusion.md).
3. In decreasing magnitude order the [ordered chart lemma](algorithmic-coverage-audit.md)
   gives a common strong output (++-+) and a common, mixed (++--) or
   affine (++++) weak output. Assign a zero corner to plus. The
   mixed/common interface therefore belongs to common and the
   common/affine interface to affine. The centered affine bias is unique.

### 3.2. Complex isolation at the winning level

Here are the system and the isolation argument used for counting.
The [isolation proof, §§1–4](milestone-8-7-isolation-audit.md) supplies
the coefficient identities and exhaustive leading-term exclusions.
Choose a common output first and divide the objective by its importance.
Write $w,L,V$ for the resulting second importance, penalty and minimum.
Then $V\le\min(1,w)v$. Put $T=1/t$ and let $r$ be the ratio of the first
weight magnitude to the second. Their signals are $tr,t/r$, with biases
$t(1-h),t(1-k)$. In the affine case only, use the reciprocal ratio as $r$.

For a normalized signal $x$ define
$P=xX-Y+1-h$, $U(x,h)=\mathbb E[P_+^2]$ and
$B(x,h)=\partial_x U=2\mathbb E[XP_+]$. Thus $T^2 F=qT^2/3-TB+U$.
Use the corresponding chamber extensions at $(r,h)$ and $(1/r,k)$
and put $D_0=(1+w)q/3-V$. For affine second output use $(1/r,h)$
for the first and eliminate the centered bias of the second, giving
$U_2=v(r^2+1)$, $B_2=2vr$ and $D_0=q/3+wv-V$.
In either case, the scaled excess over the minimum is

$$
D_0T^2-T(B_1+wB_2)+U_1+wU_2+2L .
$$

It vanishes and is stationary at every winner. Set
$E_i=-\partial_{h_i}U_i+T\partial_{h_i}B_i$ with $h_1=h,h_2=k$.
The bias derivatives, the value and the $T$ derivative imply

$$
E_1=0,\quad E_2=0\ \text{when present},\quad
P_0=U_1+wU_2+2L-D_0T^2=0,\quad Q_0=B_1+wB_2-2D_0T=0 .
$$

Dropping ratio stationarity enlarges the set. Clear powers of $r$ on
$r\ne0$ and allow complex variables. A one-coordinate projection of
this constructible set is finite or cofinite, by the elimination argument
in the isolation proof. At fixed positive $r$, unbounded $T$ would keep
the common biases bounded by their cubic equations. In the mixed case
an unbounded $k$ would instead give $k/T\to-q$ and
$B_2/T^2\to q^4/2$. Both alternatives contradict $Q_0=0$. Thus the
possible $T$ form a finite set, and the remaining nonzero bias polynomials
give finite fibers.

An infinite projection onto $r$ would allow $r\to+\infty$ through positive
integers with complex solutions. The support argument in the cited proof
takes subsequences of log magnitudes and phases. Each leading sum needs
at least two terms and all leading sums must have a common nonzero
solution after normalization. The [coefficient check](../certificates/milestone-8-7-equations-v1.json)
and [exact leading forms v2](../certificates/milestone-8-7-escape-v2.json)
give four common, four mixed and one affine possibility. The four
contradictions in §4 of that proof exclude all nine. The ratio projection
is finite. Each physical point is therefore isolated over the complex
numbers, including points with singular Hessian.

### 3.3. Count after lifting

Differentiate first, then set $r=z_0$, $T=u^2/z_0$. The
[degree calculation](../certificates/milestone-8-7-count-v1.json) uses
the following substitutions and total degrees after clearing powers
of $z_0$ in the order $E_1,E_2,P_0,Q_0$ with $E_2$ omitted in affine.

| Second output | $(h,k)$ | Degrees | Lifts | Assignments | Orbit bound |
|---|---|---|---:|---:|---:|
| Common | $(y,b/z_0)$ | 5, 5, 6, 4 | 2 | 1 | 300 |
| Mixed | $(y,b^2/z_0)$ | 5, 4, 6, 4 | 4 | 2 | 240 |
| Affine | $h=y/z_0$ | 5, 5, 4 | 2 | 2 | 100 |

The isolated-root form of [affine Bézout](milestone-8-8-exact-decision-audit.md)
bounds the number of distinct isolated zeros of each square system by
the degree product, even in the presence of other components. Each
physical orbit has two choices $u=\pm\sqrt{rT}$ and in mixed two
additional choices $b=\pm\sqrt{rk}$ since $k>0$. All lifts are isolated
by continuity on $z_0\ne0$ and finiteness of the inverse image.
Distinct physical orbits have disjoint lifts for a fixed assignment.
Common/common uses the original feature order for every $r>0$. Mixed
and affine require both assignments. Thus

$$
n\le300+2(120+50)=640,\qquad \#W\le2(640+2)=1284 .
$$

The signs used in the lift are separate from physical reversal.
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
wins at $C$ by comparison with each fixed competitor.

**Why the upper bound is strict.** Return to normalized order, with
importance $j$. Suppose $C=C(S,j)>0$ and only axes win there. Take
a sequence of winners as $\ell\uparrow C$. After a subsequence they
approach the first axis, exchanging features if needed at $j=1$.
Then $a\to1$, $b_1\to0$, $t\to0$, $c=t^2/a$ and $b_2\to\mu>0$.
The second output is eventually active on the entire input square, so
centering gives $F_2\ge v[(1-c)^2+t^2]$. Fix $0<\delta<1$. On
$X\ge\delta$ the first output is eventually active for every $Y$.
Its conditional residual variance is $t^2v$, hence
$F_1\ge q(1-\delta)t^2v$. Substituting in $J_\ell<jv$ gives

$$
2\ell<jv(2/a-t^2/a^2-1)-q(1-\delta)v .
$$

First take the limit along the sequence, then let $\delta\downarrow0$.
This proves $C(S,j)\le(j-q)v/2<jv$. At coexistence the strict
axis-only tail already forces $C(S,j)<jv$, and $0<jv$ covers the
empty improvement set. Multiplication by $M$ proves $0\le C(S,I)<A$.
The closed interval $[0,A]$ is still a valid search bracket. This
proves III. See the [boundary proof](milestone-8-6-disappearance-audit.md)
for the equivalent implemented predicate and a rational coexistence witness.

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
$R_p$ is empty. Include the axis tests. By II at most 640 off-axis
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
The [event audit](milestone-8-6-disappearance-audit.md) checks these
quantifiers in both directions. In particular radii $1/k$ give a
one-sided sequence of winning tuples, and any such convergent sequence
supplies a witness for every positive radius. A tie that persists on
an interval need never satisfy the exchange predicate.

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
   The root argument below fixes counts and coincidences. Induction gives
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

**Why the stacks work.** On each connected parent all projected
coefficients have constant sign. Thus each surviving degree is fixed.
For specialized $f,g$ of degrees $m\ge n>0$ and $0\le i<n$, the pivot
at $i$ tests the square linear map from $(u,v)$ with
$\deg u<n-i,\deg v<m-i$ to the coefficients of $uf+vg$ in degrees
$m+n-i-1$ through $i$. If $d=\deg\gcd(f,g)$ and $i<d$, the reduced
pair $(g,-f)/\gcd(f,g)$ is a kernel vector. At $i=d<n$ an image of
zero implies $\deg(uf+vg)<d$. Divisibility by the gcd forces the sum
to vanish, and coprimality after cancellation forces $u=v=0$.
Thus the first nonzero pivot gives $d$, with all zero meaning $d=n$.
Constant polynomials and the derivative of a linear polynomial need
no such tests. These are the [audited pivot tests](milestone-8-8-exact-decision-audit.md).

Applying this to derivatives fixes distinct complex root counts. Applying
it to pairs fixes the sum of the smaller multiplicities at common roots.
Locally, disjoint disks around the distinct roots of the union keep their
multiplicities for each polynomial, by continuity of the monic root
multisets. Fixed distinct-root counts prevent splitting. Conjugation
preserves reality of the real sections. No existing coincidence can be
lost without lowering a pair gcd degree, since separated disks cannot
acquire coincidences locally. Connectedness now fixes incidences and
order, giving continuous real sections and connected intervening sectors.
On each such cell a polynomial vanishes throughout or has constant
nonzero sign. Induction handles lower-dimensional parents as well.

**Whole parameter space.** Leave $(S,I,\lambda)$ free as a common
prefix and project the winning graphs, label tests and event formulas
together, renaming bound variables to avoid capture. On a parameter
cell every accepted output tower consists entirely of sections, since
any sector admitting completions throughout would give infinitely many
outputs over a single parameter triple, contradicting II. Thus the towers
give all branches with fixed label tests and counts. Here the output
coordinates are only the value and the winning tuple. Additional
comparison witnesses remain quantified. Include the relative
boundary formulas of §5 for the finitely many possible patterns in a
further common refinement if desired. This construction retains parameter
cells of every dimension and distinguishes a bound variable used in an
event test from a free winner coordinate.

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
The [8.3 point check](../experiments/check_m8_3_master.py) isolates the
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

### Two comparisons that distinguish the endpoint cases

At $S=3/5,I=9/10$ the [rational witness](../certificates/milestone-8-6-boundary-v1.json)
$(9/10,-7/10,9/100,3/20)$ has $A-J_{1/40}=372094489/252105000000>0$.
Thus $C>1/40>7/300=(j-q)v/2$. Section 4 forces coexistence independently
of the detailed threshold computation. The unique off-axis orbit at the
threshold still uses the global exclusion proof.

For $S=1/2$, the [restricted examples](../certificates/milestone-8-8-rays-v1.json)
compare the axes to a family with weights $(\sqrt r,-\sqrt r)$ and biases
$r/2$. Its endpoint at $I=1$ is $1291/90112$. To see why it cannot serve
as the global threshold, keep $r=1/2$ and vary both biases to $h/2$,
$0<h<1$. The [direct integral](milestone-8-9-case-reconciliation.md)
gives either unweighted loss as

$$
F(h)=5/64-h/8+3h^2/32+h^3/12-h^4/64 .
$$

At $h=7/16$ we have $F=601309/12582912$ and $F'=-23/65536$.
At $\ell=2(5/48-2F)=18017/1048576$ the tuple ties the axis, since
the penalty is $\ell/2$. Increasing $h$ slightly then beats the axis.
Consequently $C(1/2,1)>18017/1048576>1291/90112$. With $2(5\min(1,I)/48-(1+I)F)$ in place of $\ell$, the
[exact comparisons](../certificates/milestone-8-9-rays-v1.json)
also separate the other four positive restricted endpoints at
$I=9/10,10/9,\sqrt{9/10},\sqrt{10/9}$. The zero restricted
endpoint at $I=1/2$ gives no conclusion about the full threshold there.

**Counts at ties.** The [equal-importance diagram](milestone-4-complete.md)
counts a swapped asymmetric family as four physical tuples. At its
triple point there are three off-axis and two axis sign orbits, giving
ten configurations. An interior six-way tie has three off-axis orbits.
In the [fixed coexistence case](../certificates/exact-tie-three-fifths.json)
at $S=3/5,I=1$ the same physical count comes from one off-axis and
two axis orbits. The [case comparison](milestone-8-9-case-reconciliation.md)
identifies all five fixed roots and distinguishes their independent
global exclusions from the local root tests.

## 8. Evidence and scope

This document integrates the [8.3 theorem](milestone-8-3-master-theorem.md)
and the [8.9 revisions](milestone-8-9-case-reconciliation.md). The
[register](milestone-8-2-theorem-register.md) distinguishes proof inputs
from rejected claims and unverified extensions. The following map uses
identifiers in the
[dependency graph](../certificates/milestone-8-2-dependencies-v1.json).
The rule numbers refer to the [earlier theorem](final-classification-theorem.md).
The [Milestone 7 addendum](milestone-7-completion.md) proves finite
multiplicity. In this assembly the **BOUND** entry uses the stronger
[8.7 count](milestone-8-7-isolation-audit.md), **CUT** includes the
[strict bound](milestone-8-6-disappearance-audit.md), and **PROJECT**
uses the [specialization proof](milestone-8-8-exact-decision-audit.md).
Earlier documents and their receipts retain their historical statements.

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

### Dependencies and verification limits

- **Analytic deductions.** Attainment, candidate coverage, the value
  comparison, physical recovery, the cut and the boundary predicates
  are proved in §§1–5. The compactness and chart arguments work before
  any isolation assumption. The sign and bias reduction uses the cited
  analytic and computer-assisted comparisons.
- **Computer-assisted lemmas.** The sign exclusions, polynomial identities,
  leading forms and lifted degree checks have their own exact witnesses
  and adverse tests. Only escape v2 is accepted. A singular minimum is
  allowed. The [seam check](../certificates/milestone-8-7-seam-v1.json)
  exhibits exactly one sign orbit with Hessian nullity one.
- **Imported mathematics and implementation.** The [assumption review](milestone-8-8-exact-decision-audit.md)
  identifies the real-algebraic decomposition and isolated-root theorems
  and the exact arithmetic needed for execution. The construction assumes
  sufficient resources. The checks use shared libraries and establish
  neither their formal correctness nor a general runtime estimate.
- **Worked evidence.** The examples exercise the general proof and retain
  their prior global certificates. The [8.9 reconciliation](../certificates/milestone-8-9-reconciliation-v1.json)
  compares the diagram and the audited statements. The unrestricted
  anchor computation remains unrun. No claim of a smallest geometric
  partition, external acceptance, formal verification or novelty is made.

### Reproduction

The [input record](../certificates/milestone-8-10-inputs-v1.json)
freezes the earlier checks, receipts and their direct sources. The
[assembly checker](../experiments/check_m8_10_master.py) checks this
document against those inputs, exercises false claims and recomputes
the statement and example comparisons. The
[replay driver](../experiments/replay_m8_assembly.py) runs the Milestone 8
checks in separate interpreters with per-job logs. It leaves earlier
global exclusion runs under their original verification scope.

Run from the problem directory with Python 3.13.4 and the
[repository dependencies](../requirements-m7.txt). The working environment
used SymPy 1.14.0, python-flint 0.9.0, z3-solver 4.16.0.0 and NumPy 2.5.5.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
& $py -B -X int_max_str_digits=0 experiments/replay_m8_assembly.py
~~~

For a focused replay of the final comparison alone use the same interpreter.

~~~powershell
$logs = "experiments/output/m810-" + [guid]::NewGuid().ToString("N")
& $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B -X int_max_str_digits=0 experiments/check_m8_10_master.py
~~~
