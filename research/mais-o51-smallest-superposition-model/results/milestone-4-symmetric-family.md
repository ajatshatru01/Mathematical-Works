# Unique competitive equal-magnitude branch at every sparsity

**Verified theorem.** For each 0<S<1 and I=1 there is one real analytic positive restricted disappearance threshold M(S). For each 0<lambda<=M(S), exactly one equal-magnitude non-axis orbit attains the best equal-magnitude loss, and it has negative interference and equal biases. Its loss is below the axis optimum for lambda<M and equal at M. Every equal-magnitude non-axis configuration is worse than the axes for lambda>M. This identifies every possible symmetric winner below global disappearance throughout the plane; unequal magnitudes may preempt it.

## Bias signs and the shape parameter

Fix squared weights r>0 of equal magnitude. At any fixed sign, minimizing the sum of scalar losses over two independent biases has the same value as minimizing over a common bias by exchange symmetry. For positive interference and a common bias, both outputs are identical. Their squared-error sum has expectation at least E[(X-Y)^2]/2=v, by completing the square around (X+Y)/2. The positive penalty excludes this case whenever an axis can compete. For negative interference the optimal scalar bias at fixed r is unique by the opposite-sign theorem, so independent optimizing biases coincide.

Write D=X-Y, H=b/r, p=(D+H)_+, A=E[p^2], B=E[Xp]. After minimizing the full equal-magnitude objective over r the value is 2q/3-2 B^2/(A+lambda), at r=B/(A+lambda) on live shapes. For H<=-1 the output is dead. For -1<H<=0 write u=-H. Conditional on D=z in (u,1), the single-atom and double-continuous densities are Sq and q^2(1-z) respectively. Hence

    m(z)=E[X | D=z]=z+q*(1-z)^2/(2*(1-q*z)).

The last term is positive and strictly decreasing in z. Therefore m(z)/(z-u) is strictly decreasing on (u,1). With respect to the measure p times the D distribution on this interval, that ratio has strictly negative covariance with p=z-u. In unnormalized expectations this says E[X 1_{D>u}]*A-B*E[p]>0. For u=0 the atom at D=0 has X=0 and contributes no first-order term. Consequently the derivative of B^2/(A+lambda) in H is positive at every such shape by differentiation of the two moments. Thus no competitive restricted minimizer occurs at H<=0. At H>=1 both outputs are fully active, and even optimal affine biases give loss v*(1+(2r-1)^2)+2 lambda r^2>v.

## Exact branch and threshold

All competitive stationary shapes therefore have 0<H<1 and chambers (++-+,++-+). Take A,B as above on this chamber. Equivalently use chamber_moment(S,a,-1,H) and its signal derivative at a=1 to compute A and 2B. Bias stationarity and the scale equation yield

    r(S,H)=2 B_H/A_H,
    Lambda(S,H)=B/r-A,
    V(S,H)=2q/3-2rB.

Both A_H=2E[p]>0 and B_H=E[X 1_{D+H>0}]>0 here. The rational checker proves Lambda(0)<0<Lambda(1), with arguments denoting H endpoints at fixed S, and partial_H Lambda>0 wherever Lambda>=0. It covers the unit (H,S) square by proving either the positive derivative numerator or the strict negativity of Lambda. After removing positive factors S and 1-S, the comparison takes ten rational Bernstein leaves. Thus exactly one H0(S) satisfies Lambda=0, and Lambda increases up to H=1 on [H0,1]. Each stationary shape there has positive scale, and partial_H V=2r^2 partial_H Lambda by stationarity of its two optimized parameters.

At lambda=0 a feasible symmetric trial r=1/2, b=mu has full-affine error v. Its ReLU strictly improves this value on a set of positive probability (for example X=0,Y>q), since clipping a negative prediction strictly improves squared error to a nonnegative target. Hence the best symmetric value at zero is strictly below v. It is attained: a sublevel strictly below v has bounded r by the scalar lower bound, bounded optimizing biases by nondeadness and the double atom, and excludes the r=0 optimum 2v. The preceding shape exclusions apply at zero for a sub-axis optimizer, so H0 attains that value. At H=1 stationarity gives positive regularization and a fully active loss strictly above v. Hence there is a unique Ht(S) in (H0,1) with V=v, and M(S)=Lambda(S,Ht). Nonzero derivatives give analyticity on the open sparsity interval. For 0<lambda<=M the candidate at Lambda=lambda competes with the axes. Any restricted tie or improvement with value <=v is attained or itself a minimizer if no improvement exists: bounded r follows directly from the penalty, nondeadness bounds the biases, and r=0 gives at best 2v. It must satisfy the same unique shape equations. Above M every non-axis point pays strictly more than at M. For actual global selection the remaining comparison is with unequal magnitudes.

Replay with python experiments/check_symmetric_family.py. The explicit global crossing proofs near one half and the sparse exchange use this same restricted family.
