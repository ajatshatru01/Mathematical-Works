# Two proof details for the Milestone 8.2 register

**2026-12-24.** Throughout, $0<S<1$, $q=1-S$, $\mu=q/2$ and
$v=q/3-q^2/4$. The scalar loss $F_S$ and the model are as in the
[objective reconciliation](milestone-8-1-reconciliation.md).

## BARRIER — the part of T38 needed for sign exclusion

**Verified correction.** For all $\alpha,\beta>0$ and $b\le-\alpha$,
$F=F_S(\alpha,+\beta,b)>v$. This is the only lower-region conclusion
from [T38](positive-sign-bias-structure.md) used in the
[sign exclusion](milestone-4-sign-exclusion.md).

In the chamber with only the double endpoint active, set
$x=-(\alpha+b)$, $y=-(\beta+b)$, $z=\alpha+\beta+b$, all nonnegative.
Then $\alpha=y+z$, $\beta=x+z$. The printed identity in T38, item 2,
is **disproved**. At $S=1/2,\alpha=\beta=2,b=-3$, its left side is
$19/2$ and its right side is $19$. The [original verification
code](../experiments/certify_positive_bias_structure.py) includes the
factor $q$ in the right side. The correct identity is

$$
\frac{12\alpha^2\beta(F-v)}q
=q\left[3x(y+z)^2+3y^2z+yz^2((z-2)^2+2)
+z^3((z-3/2)^2+3/4)\right].
$$

Indeed only the continuous square contributes a nonzero prediction,
so $F-v=q^2[1/4+z^4/(12\alpha\beta)-z^3/(3\alpha\beta)
+z^4/(12\alpha^2\beta)]$ by the moment derivative. Expansion gives
the displayed polynomial. For $z>0$ its last term is strictly positive.
At $z=0$, $x=\beta$ and $y=\alpha$ are positive.

When all corners are inactive, $F-v=q^2/4$. In the remaining chamber
put $u=\beta+b\ge0$, $w=-(\alpha+b)\ge0$. Substitution gives

$$
12\beta(F-v)/q=3qw+4u^3+qQ(\alpha,u),\qquad
Q(a,u)=a^3+(4u-3)a^2+(6u^2-8u+3)a+3u-6u^2.
$$

Here $\partial_a Q=3(a+(4u-3)/3)^2+2u^2/3$. It is nonnegative and
cannot vanish throughout any interval of positive length. Hence
$Q(\alpha,u)>Q(0,u)$ and
$4u^3+qQ(0,u)=u[4(u-3q/4)^2+3q(1-3q/4)]\ge0$.
The three closed cases exhaust $b\le-\alpha$, including coincident
corners. This repairs the displayed equality without changing the
strict exclusion. No unrestricted bias uniqueness is used.

## TRIAL — participation at equal importance

**Verified analytic witness.** For every admissible $S$,
$$
\lambda_c(S,1)\ \ge\ qS^4(1/3+q/4)>0.
$$

Take $(w_1,w_2)=(1,-1)/\sqrt2$ and $b_1=b_2=q/2$. Both residuals
before clipping equal $(X+Y)/2-\mu$, so the unweighted sum of squared
errors has mean $v$ by independence. Clipping improves the first error
when $Y>X+q$. Write $d=Y-X-q$ there. The prediction changes from
$-d/2$ to zero, saving $Xd+d^2/4$. The other output contributes the
same saving with the inputs interchanged. The two edge events together
save $2Sq\int_q^1(y-q)^2/4\,dy=qS^4/6$. The two continuous triangles save
$$
2q^2\int_0^S\int_0^{S-x}(xd+d^2/4)\,dd\,dx=q^2S^4/8.
$$
The atom at the origin contributes no saving. The penalty is $\lambda/2$.
Thus the trial beats the best axis strictly below the stated bound.
At equality it matches the axis, with no implication of global optimality.

For normalized importance $0<I\le1$, the same fixed trial at zero
penalty has $F_1+F_2<v$. In particular $F_2<v$ and
$F_1/(v-F_2)<1$. This supplies the strict $I_*(S)<1$ step in the
[participation argument](milestone-5-unequal-participation.md) directly,
without importing the full equal-importance phase diagram or assuming
a zero-penalty optimizer exists.

## Exact checks

Run `python -B experiments/check_m8_2_identities.py` from the problem
directory (Python 3.13.4, SymPy 1.14.0). The [check](../experiments/check_m8_2_identities.py)
uses the [direct cross moments](../experiments/algebraic_candidates.py).
It rejects the printed equality before testing the corrected identities,
and compares the integrated gains to the model at symbolic sparsity.
The signs and coverage are justified above. No sampling or rounding is used.
