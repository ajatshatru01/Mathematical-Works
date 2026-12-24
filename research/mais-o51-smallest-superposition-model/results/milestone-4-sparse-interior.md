# Sparse equal-importance minimizers below disappearance

**Verified analytic theorem.** Put q=1-S, I=1. For every fixed 0<epsilon<1/3 there is q_epsilon>0 such that, simultaneously for 0<q<q_epsilon and 0<lambda<=(1/3-epsilon)q, exactly two weight configurations globally minimize. They have opposite signs, equal weight magnitudes and equal optimal biases. Uniformly on this strip, writing L=lambda/q, the common squared weight tends to 1/(1+3L), in the sense that the difference tends to zero. For L in a compact subset of (0,1/3) the common bias divided by q tends uniformly to (1-1/(1+3L))/2. No explicit q_epsilon is claimed.

## Compactness and the limiting problem

Take any sequence q tending to zero with L in [0,1/3-epsilon]. Pass to a subsequence L tending to l. A symmetric opposite-sign trial with a=c=r=1/(1+3L) and zero biases has objective divided by q tending to the minimum of

    H_l(a,c)=((1-a)^2+(1-c)^2)/3+2l ac

over [0,1]^2. Indeed each rare single-uniform input contributes (1-r)^2/3, the double atom vanishes, and the double-uniform event has probability q^2 and bounded residuals. H_l is strictly convex for l<1/3, and the unique minimum at (r_l,r_l), r_l=1/(1+3l), has value 2l/(1+3l)<1/3, also at l=0. The strict gap is uniform under the stated epsilon restriction.

For every true optimizer each scalar loss is therefore <=q(1/3-delta) for a common delta>0. The scalar theorem for a>1 bounds its loss below by q*((a-1)/(a+1))^2/3, which bounds both squared weights uniformly. The dead plateau costs q/3, so every bias is bounded below by minus the sum of the bounded signal and interference magnitudes. The double atom bounds the positive part of each bias by O(sqrt(q)). Pass to converging weights and biases; each limiting bias is nonpositive. The universal scalar lower bound divided by q tends to (1-a)^2/3 for a<=1 and to ((a-1)/(a+1))^2/3 for a>=1. In the sum of these two bounds plus the limiting penalty, replacing an argument above one by one strictly decreases the bound. Thus its unique global minimum is the same (r_l,r_l) as on the unit square. Comparison with the trial forces both squared weights to converge to r_l.

For either coordinate the event with uniform target input and zero other input contributes, after division by q, the integral of (x-ReLU(r_l*x+b))^2 on [0,1] in the limit. For b<=0 and r_l<=1 this is minimized uniquely at b=0 since r_l>0. Its minimal value is (1-r_l)^2/3. Both single-target terms must attain these minima since their sum with the limiting penalty already saturates the trial bound. Hence both biases tend to zero. Positive interference would then add a strictly positive limit on the event with target input zero and other input uniform. Therefore all sufficiently late minimizers have negative interference. These compactness deductions apply to arbitrary choices of global minimizer.

## Strict convexity near all competitive configurations

Use coordinates a,c,b1,b2 and t=sqrt(ac) in the negative sign. All weights are in a fixed neighborhood of the positive pair (r_l,r_l). Separate the loss by input events. The double atom contributes the convex function S^2[(b1)_+^2+(b2)_+^2]. For one output the single-uniform events contribute

    Sq integral_0^1 (x-ReLU(a*x+b))^2 dx
      + Sq integral_0^1 ReLU(b-t*y)^2 dy.

For small |b| the second integral is (b_+)^3/(3t). Its Hessian in a,c,b has norm O(|b|) on the neighborhood. The first integral equals the full-affine quadratic integral of ((1-a)x-b)^2 for b>=0. For b<0 the correction is an integral over [0,-b/a] of x^2-((1-a)x-b)^2; changing variable x=(-b)z/a expresses it as b^3 times a smooth function of a. Thus the correction Hessian has norm O(|b|) on either side. The double-uniform event contributes q^2 times a function with uniformly bounded chamberwise second derivatives on a neighborhood independent of q: the truncated-power formula at S=0 has only powers of the signal and interference in its denominators, both bounded away from zero. First derivatives agree across interfaces. These bounds apply with the coordinates interchanged for output two.

For 0<=l<=1/24, the single-target quadratic form per output, with the Hessian factor of two removed, is

    (delta b+delta a/2)^2+(delta a)^2/12.

After division by q the limiting penalty adds 2l*delta a*delta c to the two-output form. Strict positivity follows since l<1/12, including in the bias directions. The double atom adds nonnegative curvature. Shrinking the convex neighborhood of the limit and taking q small gives a uniformly positive chamberwise Hessian for the full objective at fixed q.

For 1/24<l<1/3, r_l<1. For large sequence indices a,c<1 and the opposite-sign bias theorem gives b_i>(1-a_i)q/2>0 at any minimizing configuration. Restrict the convex neighborhood to positive biases. The double atom then gives a bias Hessian bounded below by the identity. After eliminating these two directions by the Schur complement, the weight Hessian divided by q tends, as the neighborhood shrinks and q tends to zero, to the matrix with diagonal 2/3 and off-diagonal 2l. Indeed the weight-bias block is O(q), so the Schur correction is O(q^2). This matrix is positive definite because l<1/3. The full chamberwise Hessian is therefore positive definite throughout this restricted neighborhood as well.

On a straight segment, the finitely many semialgebraic activation chambers and their matching first derivatives transmit the positive lower bound to strict convexity, also on interface segments by continuity from an adjacent chamber. Two distinct optimizers for the same parameters in such a convex neighborhood are impossible. A failure of eventual uniform uniqueness would give sequences of two distinct optimizers at the same parameters converging to the pair just considered, contradicting this strict convexity. Symmetry now forces a=c and b1=b2. The two simultaneous sign reversals give precisely the two stated configurations. The compactness argument also proves the uniform weight limit.

For l bounded away from zero and 1/3 the biases are positive. At a minimizing positive bias differentiate the four event contributions above. The double atom contributes 2S^2 b, the single-target term contributes 2Sq*(b-(1-a)/2), the second single term is O(q b^2), and the double-uniform term is O(q^2) uniformly. Since b tends to zero, stationarity gives b/q-(1-a)/2 tending uniformly to zero.

## Symmetry-breaking boundary layer

For all sufficiently sparse inputs the interval immediately below disappearance contains only asymmetric winners (milestone-4-dense-and-crossing.md). Let B(q) be the infimum of regularizations in (0,lambda_c) admitting an asymmetric global minimizer, which consequently exists for those q. The theorem gives liminf B(q)/q>=1/3, and B(q)<=lambda_c with lambda_c/q tending to 1/3 gives the matching upper bound. Thus the first loss of global equal-magnitude symmetry satisfies B(q)/(1-S) tending to 1/3. This does not specify the number or positions of exchanges inside the remaining boundary layer.

## The jump amplitude tends to zero at the sparse endpoint

**Verified.** Choose any sequence S tending to one and any non-axis minimizer at its equal-importance disappearance threshold. Orient squared weights a>=c and write d=sqrt(c/a). Then d tends to zero, a tends to one, c tends to zero, and the interference sqrt(ac) tends to zero. Thus coexistence persists at every sufficiently sparse fixed S, while the size of its jump vanishes in the limit. In addition,

    liminf (lambda_c-q/3)/q^2 >= -3/4.

To prove the shape statement recall lambda_c/q tends to 1/3. The penalty gives a uniform bound on sqrt(ac). If along a subsequence d tends to d0>0, both squared weights are consequently bounded. The single-target and scalar bounds from the preceding compactness proof apply with l=1/3. On the unit square the limiting lower bound is (1+(a+c-1)^2)/3. Arguments exceeding one strictly increase the bound relative to clipping each to one, by the scalar loss and the nondecreasing penalty. The limiting objective is v/q tending to 1/3, so a+c tends to one, both limits are positive, and both are strictly below one. Biases tend to zero and interference must be negative by the same single-input equality argument. Both biases are positive eventually by opposite-sign bias stationarity and a,c<1; the bias derivative computation above gives b1/q tending to (1-a_limit)/2 and b2/q tending to (1-c_limit)/2.

At each d normalize the scale so the base squared weights are a0=1/(1+d^2), c0=1-a0 and t0=d*a0. The physical configuration is obtained by multiplying these three coefficients and the base biases by a common scale k=a+c tending to one. Therefore the base biases are q*c0/2+o(q), q*a0/2+o(q). Write A for the sum of normalized output second moments and B for the sum of cross moments with targets. At a threshold tie the actual scale maximizes the quotient, since any larger quotient would beat the globally optimal axis at equality. The maximized quotient is

    (B^2/(q/3+q^2/4)-A)/(2*t0^2).

For d in any compact subinterval of (0,1] its expansion through order q^2 is unchanged by replacing the base biases by q*c0/2, q*a0/2. Indeed the atom contributes the squared positive bias to A; perturbing it by o(q) changes A by o(q^2). Single-input moments have weight O(q), so their change under this perturbation is o(q^2) by Lipschitz continuity on the bounded domain. Double-uniform terms have weight q^2 and uniformly continuous integrands. B=O(q), so an o(q^2) change in either moment alters the quotient by o(q^2). For the expansion itself the target-only event is active at these positive biases. On the interfering-only event the positive output is supported on an interval of length O(q/t0), hence contributes o(q^2). On the double-uniform event one can set the biases to zero at a cost O(q^3). These arguments give uniform remainders on compact d ranges away from zero and continuity of both coefficients at d=1, even where the last corner crosses an interface. For fixed 0<d<1 the exact moment check in check_sparse_jump_limit.py gives

    q/3 + q^2 K(d) + o(q^2),    K(d)=(3d^3-4d^2-d-18)/24.

The checker uses the actual ++-+ and ++-- chambers, valid for every fixed d strictly between zero and one at sufficiently small q. Since K'(d)=(d-1)(9d+1)/24<0, any fixed ratio in (0,d0) gives a feasible scale-optimized quotient with larger second-order coefficient than the alleged sequence of global ties at d tending to d0. This contradiction forces d to zero. Then c=d*sqrt(ac) tends to zero by the uniform penalty bound. The weak scalar lower bound alone tends to 1/3 after division by q. The strong scalar bound must tend to zero, which forces a to one (including exclusion of unbounded a); hence t tends to zero. Finally testing every fixed d and taking the supremum of K(d) as d decreases to zero proves the stated one-sided second-order bound. No exchange of the d and q limits is required.
