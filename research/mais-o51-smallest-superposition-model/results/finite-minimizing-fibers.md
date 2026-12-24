# Every minimizing fiber is finite

**Analytically proved.** For each fixed real 0<S<1, I>0 and lambda>0,
there are finitely many global minimizing quadruples. No continuous
family occurs, including at disappearance, ties or activation interfaces.
Singular isolated winners are allowed. This strengthens the occurrence
audit without changing the selector.

## Reduction to four equations

The axis fibers are finite. Use the sign, positive-bias and ordered
chart theorems for the rest. First consider the two non-affine charts.
Choose either feature ordering and divide the objective by the importance
of the larger-magnitude feature. Write w>0 for relative weak importance,
L>0 for rescaled penalty, V for rescaled minimum, q=1-S and
v=q/3-q²/4. The axis comparison V<=wv gives

    C=(1+w)q/3-V >= q/3+w q²/4 > q/3.

Set t=|w1 w2|, T=1/t, a=|w_strong/w_weak|, b_strong=t(1-h),
b_weak=t(1-k). The signal coefficients are ta and t/a. Write
A(x,h) for the chamber polynomial continuation of E[(xX-Y+1-h)_+²]
and B=A_x (twice the cross moment). The strong chart is common. The
weak chart is common or mixed. Subscripts 1,2 indicate (a,h),(1/a,k).
The scaled objective difference is

    T²(J-V) = CT² - T(B1+wB2) + A1+wA2+2L.

Its value and first derivatives vanish at a winner. In particular,
with E=-A_h+T B_h, necessarily

    E1=E2=0,    B1+wB2=2CT,    A1+wA2+2L=CT².              (1)

The chamber formulas agree to first order at the seam, so (1) also
holds there. No ratio stationarity equation is needed.

The common formulas, with p=1+S, are

    A=q x²/3+qp x/2+(2S+1)/3-(qx+p)h+h²-Sq h³/3-q²h⁴/(12x),
    B=2qx/3+qp/2-qh+q²h⁴/(12x²),
    E=q(x-T)+p-2h+Sq h²+q²(x+T)h³/(3x²).

For mixed, A and B are polynomials in x,h with leading h terms
-q h³/3 and q² h²/2 respectively, and

    E=q h²+(q²T-xq²-2)h+(x²q²+3xq+3p)/3-T(q+2xq²/3).

These identities follow by expanding the truncated moments. The checker
`experiments/check_finite_fibers.py` verifies them and the exceptional
balances below. See `certificates/finite-fiber-identities-v1.json`.

## Why complex limits suffice

Clear denominators in (1) on a nonzero. Its complex solution set is
constructible. By the constructible image theorem its projection to one
complex coordinate is finite or cofinite. Thus infinitely many ratios
would provide solutions for a sequence of positive real a tending to
infinity. The other variables may be complex. No sign, chamber or
reality constraint on them will be used. All size estimates below use
absolute values and subsequences in the extended complex plane.

At any fixed positive a, infinitely many T would likewise give a sequence
with |T| tending to infinity. Each common bias variable stays bounded,
since dividing E by T yields a cubic with nonvanishing limiting leading
coefficient. A mixed bias k is bounded or k/T tends to -q, by the
quadratic equation (divide by Tk on any unbounded subsequence). In the
latter case B2 grows quadratically in T. In the former, both B's are
bounded. Neither permits the linear equation in (1). Thus finitely many
T occur for each physical a, and at fixed a,T the bias equations are
nonzero polynomials (the common quadratic coefficient Sq is nonzero).
It remains to exclude unbounded a.

## The three possible scale limits

Pass to a subsequence with T/a tending to u on the complex sphere.
When |T| is at least a fixed positive multiple of a, weak common k
is O(a^(-2/3)). Indeed divide its equation by T, whose cubic coefficient
then has magnitude comparable to a² while the other coefficients are
bounded. Equivalently rescale k by a^(-2/3) to get a bounded-root cubic.
Then A2,B2 are bounded. Weak mixed k is bounded or k/T tends to -q
as above, uniformly for x=1/a. Take subsequences whenever needed.

**1. u=0.** The strong equation gives h=O(a), since a larger order
would leave the cubic dominant. Any nonzero limit c of h/a must equal
-3S/q by division by a². If h=o(a), the quadratic term dominates the
cubic for large |h|, so h=O(sqrt(a)). In either case B1=O(a²), hence
B2=O(a²). For weak common this forces k bounded by the term q²a²k⁴/12
in B2. For mixed the leading quadratic gives k=O(a), but the mixed
equation further gives k=O(1+|T|)=o(a).

If c is nonzero, A1/a³ tends to -Sq c³/3-q²c⁴/12=-Sq c³/12,
which is nonzero. Weak common A2=O(a), and mixed A2=o(a³).
This contradicts (1). If h=O(sqrt(a)), then B1=O(a), so B2=O(a)
and mixed k=O(sqrt(a)). In both weak charts A2=o(a²), while
A1/a² tends to q/3. Again (1) is impossible.

**2. u finite and nonzero.** Weak A2=O(a³), B2=O(a²), hence
B1=O(a²). Its quartic term forces h=O(a), even at u=-1.
Take h/a tending to c. If c=0, the strong equation again gives
h=O(sqrt(a)). Then B1=O(a), ruling out the large mixed root.
Both weak moments are bounded. The last two equations in (1) yield
2Cu=2q/3 and Cu²=q/3, so u=1 and C=q/3, excluded strictly.

If c is nonzero, the strong equation forces q(1+u)c=-3S, so u cannot
equal -1. Now B1/a² tends to q²c⁴/12, nonzero. Hence cancellation
requires the large mixed root k/a tending to -qu. Both leading A
terms must cancel as well. The limits of A1/(a B1) and A2/(a B2)
must therefore agree. They are (1+4u)/3 and 2u/3 respectively.
Thus u=-1/2 and c=-6S/q are real. The leading coefficient of the
combined B is then 108S⁴/q²+w q⁴/8>0, contradicting cancellation.

**3. |u| infinite.** Here h=o(a). Otherwise on a subsequence
|h|>=epsilon a, and the strong cubic dominates every other term in E1,
including T. Hence B1=o(a²), ruling out the large mixed root.
The weak moments are bounded, so B1/T tends to 2C. Since a=o(|T|)
and h=o(a), necessarily q²h⁴/(12a²T) tends to 2C. In particular
|h| is much larger than a^(3/4), and |T|/|h|² tends to zero because
h=o(a). Dividing E1 by h² now gives Th/a² tending to -3S/q.
The dominant term of A1 is -Sq h³/3. Consequently

    A1/(T B1) ~ -4S a²/(q T h) -> 4/3.

But (1) requires the limit 1/2. This last contradiction exhausts
the scale limits.

Thus even the complex relaxation of (1) projects to finitely many ratios.
At positive ratios each remaining fiber is finite.

## A shorter direct argument for the weak affine chart

This step avoids any reliance on the earlier Hessian exclusion certificates.
Reverse the ratio coordinate for this argument alone. Write a for the
weak-to-strong magnitude ratio. The physical a is at most one, but the
complex projection argument still allows a to tend to positive infinity.
The strong common moments now use x=1/a. The weak affine bias is uniquely
centered, including at its positive-bias interface by first derivative
agreement. Its scalar loss is v[(1-ta)²+t²]. In (1) omit E2 and replace

    A2=v(a²+1),    B2=2va,    C=q/3+wv-V > wv,

where V<=v<q/3 by the other axis. At fixed positive ratio, the same
bounded-root argument at large T applies to the sole common bias.

If T/a tends to zero, B1=O(a) forces bounded h because its quartic term
is q²a²h⁴/12. Then A1=O(a), contradicting A2's quadratic contribution.
If |T| is bounded below by a positive multiple of a, the common small-signal
estimate above gives h=O(a^(-2/3)) and bounded A1,B1. Thus T/a tends
to wv/C by the B equation and C(T/a)² tends to wv by the A equation.
This requires C=wv, impossible. These subsequence cases exhaust the
possibilities and prove finiteness also for the affine chart.

Restoring the two orientations, both signs and the finite axis sets
proves the claim. The argument uses strict positivity of S,q,w. No
statement about zero penalty or endpoint input distributions is required.

## A coarse uniform bound

The proof establishes complex isolation at every physical root of (1).
Indeed the complex ratio projection is finite and the full complex
fiber over each positive ratio is finite. Clearing powers of a does
not affect isolation near a positive ratio. Extra components at a=0
or at nonphysical ratios cause no problem for the affine Bézout bound
on isolated complex roots, which allows other components.

Reconstructing D=T²(J-V) from the original scalar losses, use D_h,
D_k (omit in affine), D_T and D-T D_T. The numerator total degrees
in the unknowns are at most (4,7,8,7), (4,4,4,6) and (7,7,7) for
common, mixed and affine respectively. This gives at most 1568, 384
and 343 isolated roots per orientation. Counting both orientations,
both signs and at most four axes gives 4+4(1568+384+343)=9184.
This counts many extraneous candidates and is not a sharp bound.
The degree check and the centered affine identity are reproduced in
`experiments/audit_fiber_equations.py` and
`certificates/fiber-equation-audit-v1.json`. Both checkers require
assertions enabled. Their symbolic checks support the analytic argument,
which supplies the isolation step.
