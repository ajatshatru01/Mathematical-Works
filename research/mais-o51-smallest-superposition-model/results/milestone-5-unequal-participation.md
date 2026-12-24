# Unequal importance: participation and the sparse disappearance boundary

**Verified analytic results with exact symbolic checks.** Write \(q=1-S\), \(v=q/3-q^2/4\), and take feature importances \(1,I\), with \(0<I\le1\). The feature swap sends \(I>1\) to \(1/I\) and \(\lambda\) to \(\lambda/I\). Write \(a=w_1^2,c=w_2^2,t=|w_1w_2|\), so \(ac=t^2\). The individual reconstruction losses \(F_1,F_2\) exclude the penalty. The best axis costs \(Iv\).

## Sign and bias reduction on the whole parameter space

At any non-axis global minimum, \(F_1+F_2\le (F_1+IF_2)/I<v\) because the penalty is strictly positive. Both biases separately minimize their scalar losses. These are the only network-level hypotheses used in the positive-sign exclusion of [the equal-importance sign proof](milestone-4-sign-exclusion.md). In particular its upper-sparsity tests use the **unweighted sum** of the selected loss and a lower bound for the other. Its single-event bounds, the exclusion of a signal at least nine in the weak-signal case, and its two nonnegative-intercept exclusion all use that same unweighted budget. At equal magnitudes the two positive-sign scalar problems agree and one may choose identical minimizing biases to evaluate the unweighted sum; the identical-prediction bound then gives at least \(v\). At unequal magnitudes each surviving negative-bias coordinate has a strictly improving opposite-sign trial, and the remaining coordinates each have a nonworsening trial. These comparisons are coordinatewise at the same physical weights in magnitude. Thus multiplying by the positive importances preserves strict improvement of the total. This excludes positive interference for all \(I>0\); both optimal biases are strictly positive by [the opposite-sign bias theorem](opposite-global-bias-positivity.md).

## An exact cutoff and an explicit axis region at every finite sparsity

Define the critical importance
\[
 I_*(S)=\inf_{t>0,\ F_2<v}\frac{F_1}{v-F_2},
\]
over all weights and biases with the indicated restrictions. For \(I\le I_*\) the two optimal first-feature axes alone minimize for every positive penalty when \(I<1\). For \(I>I_*\) a strict axis-beating reconstruction exists and survives for sufficiently small positive penalty. Equality in the infimum cannot beat the positive penalty. The equal-importance theorem gives a strict witness even at some positive penalty; hence \(I_*<1\). The general quotient theorem gives
\[
 C(S,I)=\lambda_c(S,I)=\max\left(0,\sup_{t>0,\ F_2<v}
       \frac{I(v-F_2)-F_1}{2t^2}\right).
\]
In particular \(C\) is finite, convex and nondecreasing on \(0<I<1\), and continuous there. This characterization includes \(C=0\).

Here is a strictly positive explicit lower bound:
\[
 I_*(S)\ \ge\ \min\!\left\{\frac14,\frac{q^2}{54v}\left(1-\frac{\sqrt2}{9}\right)\right\}.
\]
To prove it, suppose a non-axis point strictly beats the best axis for \(I\le1/4\). The strong scalar bound gives \(a\ge1/2\), since otherwise \(F_1\ge v(1-a)^2>v/4\). Also \(v-F_2\le v\min(1,2c)\le v\min(1,4t^2)\), using the scalar bound for \(c\le1\) and nonnegative loss for \(c>1\). On double-uniform inputs pair \(y\in[0,1/3]\) with \(y+2/3\) at fixed target \(x\). If either prediction is zero the sum of errors is at least \(x^2\). Otherwise their difference has magnitude \(2t/3\) and the sum is at least \(2t^2/9\). Integrating the two disjoint intervals gives
\[
 F_1\ge \frac{q^2}{3}\min(1,4t^2)\int_0^1\min(x^2,1/18)\,dx .
\]
The integral gives the claimed coefficient. Thus no strict improvement exists below or at the displayed bound. For example \(S=3/5,\ I=1/50\) has exactly two optimal axes at every positive penalty.

## Sharp sparse asymptotics when importance scales with frequency

Set \(I=kq\), \(k>0\) fixed, and \(k_0=(2+\sqrt2)/8\). Then
\[
 I_*(1-q)=k_0q+\left(\frac{11}{32}+\frac{\sqrt2}{8}\right)q^2+O(q^3).
\]
For \(k\le k_0\), \(C(1-q,kq)=0\) for all sufficiently small positive \(q\). For every fixed \(k>k_0\),
\[
 C(1-q,kq)=q^2\left(\frac{2k-1}{6}+\frac1{96k}\right)+O_k(q^3).
\]
For all sufficiently small \(q>0\) in this latter regime exactly one unequal non-axis orbit ties the two optimal axes at disappearance, giving four configurations. Its interference tends to \(1/(4k)\). The remainder below gives an implicit analytic characterization of the finite-\(q\) threshold in this neighborhood.

### Compactness with a bound uniform down to zero interference

Consider non-axis global winners at positive penalties for a sequence \(q\downarrow0\) with \(k\) in a compact subset of \((0,\infty)\). The preceding sign theorem gives negative interference and positive biases. Competitiveness implies \(F_1\le kq(v-F_2)\) and \(F_2<v\). The scalar bound gives \(a\ge1-\sqrt{kq}\) when \(a\le1\). On the interfering-input-zero event, a signal \(s\ge1\) and positive bias incur loss at least \(Sq(s-1)^2/3\). This bounds \(a,c,t\) uniformly and gives \(a\to1\). Both biases are \(O(q)\) by bias stationarity and the double atom. As \(v-F_2\le2vc\), we have \(F_1=O(q^2t^2)\). The event \(Y=0\), \(X\) uniform, gives
\[
 Sq\int_0^1((a-1)x+b_1)^2\,dx\le F_1.
\]
The positive definite Gram matrix of \(1,x\) now bounds \(|a-1|+|b_1|\) by \(O(\sqrt q\,t)\). On the double-uniform event the strong residual consequently differs from \(\min(X,tY)\) by \(O(\sqrt q\,t)\) uniformly, using the Lipschitz property of the positive part. Since the reference residual is at most \(t\), this proves
\[
 F_1/(q^2t^2)\ge m(t)/t^2-O(\sqrt q),\qquad
 m(t)=\begin{cases}t^2/3-t^3/6&t\le1,\\1/3-1/(6t)&t\ge1.\end{cases}
\]
For \(c\le1\) use \(F_2\ge v(1-c)^2\). For \(c>1\) use the single-event bound \(F_2\ge Sq(c-1)^2/3\), where \(t\) is bounded away from zero. Substitution of \(c=t^2/a\) gives \((v-F_2)/(qt^2)\le(2-t^2)/3+o(1)\) in both cases. Thus every subsequential limit \(u\) of \(t\) lies in \([0,\sqrt2]\), and
\[
 \lambda/q^2\le f_k(t)+o(1),\qquad
 f_k(t)=k(2-t^2)/6-m(t)/(2t^2)
\]
with continuous extension to zero. For fixed positive \(t\), the trial \(a=1,c=t^2\), opposite signs and zero biases has strong loss \(q^2m(t)\) and weak loss \(Sq(1-t^2)^2/3+O_t(q^2)\). Its axis-comparison quotient divided by \(q^2\) tends to \(f_k(t)\).

### Maximization and attainment

On \([0,1]\), \(f_k=(2k-1)/6+t/12-kt^2/6\). On \([1,\sqrt2]\), its derivative is \(t[(4t-3)/(4t^5)-k]/3\); the expression in brackets before subtracting \(k\) is at most \(1/4\). At \(k=k_0\) the unique maximum is zero at \(2-\sqrt2\). For smaller \(k\) the entire function is strictly negative by its affine dependence on \(k\), including the right endpoint where it is already negative. For larger \(k\) the unique maximum is positive and occurs at \(1/(4k)\).

Consequently for \(k<k_0\) there can be no positive-penalty non-axis winner for sufficiently small \(q\). For \(k>k_0\) the trial and the uniform upper bound give convergence of \(C/q^2\) to \(\max f_k\): in applying the upper bound take global winners at penalties below \(C\) within \(o(q^2)\) of it. Every such near-threshold winner has \(t\to1/(4k)>0\). In particular the discontinuous threshold is attained for all sufficiently small \(q\). Otherwise along a sequence of such \(q\) the fixed-\(q\) nonattainment theorem would supply near-threshold winners with \(t\to0\). The same argument for \(k\to k_0\) whenever \(C>0\) gives \(t\to2-\sqrt2\), because a nonnegative limiting quotient forces this unique ratio. This proves \(I_*(1-q)/q\to k_0\) and localizes the participating configurations on its positive-threshold side.

### Analytic continuation and the second coefficient

At any of these limiting ratios \(0<t<1\) the strong and weak chambers for positive biases tending to zero are respectively \(\mathtt{++-+}\) and \(\mathtt{++--}\). Use their rational polynomial extensions about zero bias, with denominators nonzero near \(a=1,\ t>0\). At fixed \(t\) let \(E=F_1+kqF_2\) with \(c=t^2/a\). The nuisance stationarity system is
\[
 E_a/q=0,\qquad (F_1)_{b_1}=0,\qquad (F_2)_{b_2}=0.
\]
The first division is exact because the \(q=0\) terms are signal independent. At \((q,a,b_1,b_2)=(0,1,0,0)\) the Jacobian in \(a,b_1,b_2\) has rows \((2/3,1,0),(0,2,0),(0,0,2)\). The analytic implicit function theorem therefore supplies unique nuisance values near each limiting configuration, including all physical winners just localized. On this extension \(b_1=O(q^2)\) and \(b_2=q(1-t^2)/2+O(q^2)\). Substitution defines the analytic quotient
\[
 P(q,k,t)=\frac{kqv-E}{2t^2q^2},\qquad P(0,k,t)=f_k(t).
\]
The apparent singularity is removable by Taylor expansion. At the limiting maximizing ratio \(P_{tt}=-k/3<0\), so \(P_t=0\) defines a unique local analytic branch \(t(q,k)\). This is an exact finite-\(q\) threshold characterization wherever the localized positive-threshold theorem applies: \(C=q^2P(q,k,t(q,k))\). All non-axis threshold winners must be on this branch, and simultaneous weight reversal gives precisely two. The more important feature is the one with squared weight near one.

For clarity, write \(p(q,k)=P(q,k,t(q,k))\). At \((0,k_0)\), \(p=0\) and \(p_k=(2-t^2)/6>0\). Its zero set is locally an analytic graph \(k=k_*(q)\). This graph is the **actual** participation cutoff: for each sufficiently small \(q\), approach \(I_*(1-q)/q\) from above. The positive global thresholds tend to zero by continuity in importance. Their maximizing configurations lie on this same branch. Uniform localization here follows by contradiction along \(q_n\to0,\ k_n\to k_0\) from the preceding unique-zero argument and the fixed-\(q\) compactness argument for attainment. Thus the true cutoff must satisfy \(p=0\); local uniqueness identifies it. No continuation into an infeasible bias chamber is needed to assert a winning point.

Implicit differentiation yields \(k_*'(0)=-P_q/P_k=11/32+\sqrt2/8\). In the replay the numerator expansion to cubic order is evaluated along the nuisance tangent at \(q=0\). The true nuisance values differ from that line by \(O(q^2)\); stationarity and bounded nuisance Hessian make the resulting value difference \(O(q^4)\). The \(t\)-tangent drops out since \(P_t=0\). Positivity of this coefficient settles \(k=k_0\) on the axis-only side.

**Replay.** Run python experiments/check_positive_residual.py for the inherited two-band exclusion, and python experiments/check_unequal_participation.py for the two integrals, optimization signs, chamber Jacobian, quotient expansion and cutoff coefficient. The limiting arguments and branch identification above are analytic. The small-\(q\) neighborhoods are existential; the finite-sparsity lower bound in the second section is explicit. The global positive-threshold surface and the full subthreshold orbit counts for general unequal importance remain open.
