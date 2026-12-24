# Global disappearance boundary at equal importance near one half

**Verified computer-assisted theorem.** Set I=1 and J=[1/2,5017/10000]. Let u(S) be the optimized local threshold from milestone-4-dense-and-crossing.md and M(S) the maximum equal-magnitude threshold in that proof. For every S in J,

    lambda_c(S,1) = max(u(S),M(S)).

Their unique crossing Sx in J is therefore a global transition. It lies strictly between 10520508391/20971520000 and 21041016799/41943040000. For S<Sx in J exactly the four axes win at disappearance, and all global optimizers approach the axis set as regularization increases to the threshold. For S>=Sx in J exactly the four axes and the two opposite-sign equal-magnitude configurations win at disappearance. Every global optimizer below it has interference at least that of the non-axis tie. Above disappearance only the four axes win. This classification counts weights and their optimal biases. It describes the threshold on J; a full classification below threshold or outside J requires additional comparisons.

## Proof by elimination of the positive scale

For unequal or equal nonzero weights order by magnitude, let d=|w_small/w_large| in (0,1], r=w_large^2, e=sign(w1*w2). The two normalized signals are 1 and d^2 and normalized interference is ed. The biases are r times the normalized biases. Let A be the sum of second moments of normalized ReLU outputs and B the sum of their cross moments with their reconstruction targets. The total loss equals

    C-2rB+r^2(A+2 lambda d^2),   C=2q/3.

For one fully active output, relax its bias to the optimal linear intercept. Replace that coordinate's constant q/3 by v, its second moment by v*(signal^2+d^2), and its cross moment by v*signal. This lower bounds the loss of every fully active configuration. With both outputs fully active the centered loss is v*(1+(r*(1+d^2)-1)^2)+2 lambda*r^2*d^2>v. Any dead output alone costs q/3>v. In every remaining case C-v>0, and it suffices to prove that

    G=(C-v)*(A+2 lambda d^2)-B^2 > 0.

This implies strict exclusion by completing the square, with positive quadratic coefficient. For actual unrelaxed points the scale quotient is maximized at positive scale when B>0.

For 1/100<=d<=1, check_crossing_chamber.py covers all pairs of live finite chambers and fully active chambers for each sign. The four corner thresholds in each finite-bias coordinate are the negatives of 0, signal, ed, signal+ed. Their ordering is constant for 0<d<1 since 0<d^2<d<1. Interpolate adjacent sorted cuts by fractions f,g in [0,1]. Shared endpoints, including d=1, are covered by continuous extension. The resulting moments are polynomials after cancellation. Evaluate G at the lower bound -D_-(0.081)/2 on u. In the opposite-sign ++-+ pair one may alternatively use the equal-magnitude quotient at normalized bias H=0.29, a lower bound on M, and clear the positive denominator 2q/3-v. Exact rational Bernstein coefficients after affine box substitution prove one strict inequality on each leaf except the explicitly delimited curvature region. Each subdivision visits both closed children. The scale elimination and chamber inequalities are polynomial for the whole S interval, including both endpoints.

## Symmetric neighborhood

Normalize now by t=rd instead of r and use signals exp(eta), exp(-eta), where eta=-log d. The interference is -1. Write the two normalized biases as H+z and H-z. In the exceptional region 0.98<=d<=1, both biases/t (meaning original biases divided by t) belong to [0.26,0.32]. Indeed they are f and 1-d+d*g in the preceding coordinates. All four normalized corner signs for each output are ++-+ throughout. With A,B computed in these coordinates the optimal scale quotient is

    Q = B^2/(2*(2q/3-v))-A/2.

For each fixed H the gradient of Q in (eta,z) vanishes at (0,0) by interchange symmetry. The entire segment from (0,0) to (eta,z) remains in the stated box: each interpolated bias is between its endpoint and the mean, and d stays between its endpoint and one. The outward Arb checker check_crossing_curvature.py proves that the eta-eta Hessian entry is strictly negative and the two-dimensional determinant strictly positive on 69,453 closed leaves. It uses a*partial_a for a log-signal derivative, opposite signs for the first antisymmetric derivatives of the two coordinates, and equal signs for their second derivatives. Thus strict concavity along the segment gives Q<Q(0,0)<=M unless eta=z=0. At equality the restricted-threshold proof gives the unique maximizing sign and H, a unique positive scale by the strict quadratic in inverse scale, and the simultaneous weight reversals. This argument permits independent biases.

## Small ratios and the axis limit

For 0<d<=1/100 consider any global minimizer of loss <=v at lambda=max(u,M)>0. The compact scalar bound in directive-foundations-2026-11-28.md gives r<9 since 1-3q/4<0.64, hence c=r*d^2<=9/10000. The weak loss is at least v*(1-c)^2. If r<=3/4 the strong loss is at least v/16. If r>=5/4 it is at least q/243. Both bounds exceed 2vc. Consequently 3/4<r<5/4 and t<=1/80. If the weak output is not fully active, its bias is at most t, so its prediction is at most c+2t<0.027. Its loss is at least q/3-2*mu*0.027>v. Therefore the weak output must be fully active.

The strong loss is at most K*t^2, K=8v/3, since c=t^2/r. The scalar bound gives |r-1|<4t: for r<=1 use v*(r-1)^2, and for r>=1 use 16q*(r-1)^2/243. Put h=b_strong/t. The double atom gives h<2 for h>=0. For b_strong<=-r/2 the event Y=0, X in [0,1/2] costs at least S*q/24>K/80^2. Otherwise Jensen on Y=0, X uniform in [1/2,1] gives the lower bound (S*q/2)*(3(1-r)/4-b_strong)^2. Since 2K/(Sq)<4 this yields h>-5. The corners involving the strong signal are positive since r>(5+1)t. Thus the six closed h intervals in check_crossing_small_ratio.py cover both signs and all interfaces.

Take the relaxed fully active weak intercept, the strong normalized bias d*h, and the strong moment A1 and cross moment B1. Division by d^2 now gives the regular polynomial

    P(lambda,d) = ((q/3)*(A1+v*(d^4+d^2)+2 lambda d^2)
                    -(B1+v*d^2)^2)/d^2.

At d=0, P(u,0)>=0. Indeed the scale minimizing the relaxed objective is r(d)=(B1+v*d^2)/(A1+v*(d^4+d^2)+2u*d^2), analytic at zero with r(0)=1. Along this bounded-slope path the relaxed weak optimal affine intercept is strictly active for small d since its limit is mu>0. The all-sign local coefficient theorem then bounds the scaled excess at u from below in the limit. The determinant differs from the minimized excess by multiplication by the positive quadratic coefficient, and t/d tends to one. This proves the claimed endpoint bound for each closed chamber. The checker proves on each leaf either P(low,d)>0, where low=-D_-(0.081)/2, or (P(low,d)-P(low,0))/d>0. The latter difference is independent of lambda because its contribution to P is constant in d. This proves strict exclusion for d>0 even in the degenerate optimal axis direction. The replay uses 74 leaves in the negative ++-+ case and one in each other case.

## Threshold, equality cases and reproducibility

The two feasible families give lambda_c>=max(u,M). If an optimizer beat v at this regularization, the exhaustive exclusions would force it into the symmetric neighborhood where its quotient is at most M. Hence axes attain the minimum. The strict inequalities and strict symmetry argument give exactly the asserted equality cases. Strict increase of every positive-interference configuration's loss above this regularization gives axis exclusivity. If the axes alone win at equality, compactness of global optimizers implies convergence to the axis set from below. If a non-axis point ties, monotonicity of optimal interference gives the lower bound from below. Combined with the earlier explicit sparse band, the entire interval [Sx,1) has jump disappearance.

Run from the problem directory:

    python experiments/replay_crossing_boundary.py

The replay performs the algebraic crossing isolation, both polynomial exclusions, the outward curvature calculation and an independent tensor-coefficient identity check. Threshold exclusivity is false on the upper side of the crossing: the restricted comparison verifies the sign reversal at the endpoints of J and supplies the nonzero feasible witness there. The coarse subdivision uses no floating-point sign decisions. The curvature proof uses python-flint Arb at 40 decimal digits; an inconclusive interval is subdivided.

Open for Milestone 4: the disappearance behavior throughout the intermediate interval from the cubic-zero sparsity to the certified half-slice neighborhood, identification and multiplicity of global branches below the threshold over the parameter plane, and the coexisting orbit types above 0.5017 away from the previously certified neighborhoods. These obligations are outside this threshold certificate.

## Local phase diagram and cubic separation at the crossing

**Verified analytic corollary.** There is a neighborhood of (Sx,u(Sx)) with the following phase sequence as lambda increases. On the S<Sx side there is one symmetric/asymmetric exchange T(S)<M(S)<u(S). The counts are two symmetric configurations below T, six configurations at T, four asymmetric configurations on (T,u), then four axes starting at u. On the S>=Sx side there are two symmetric configurations below M, six configurations at M (symmetric and axis), and four axes above M. All these statements concern parameters inside the neighborhood. Its radius is unquantified.

To see this, at the non-axis threshold point the full Hessian of the original loss is positive definite. In the optimal-scale quotient with coordinates (inverse scale,H,eta,z), the inverse scale enters as a strictly concave quadratic. After its elimination the H curvature is strictly negative by the restricted crossing checker. The Hessian block in (eta,z) is negative definite by the curvature checker, and both mixed derivatives with H vanish by interchange symmetry. Restoring the scale by the Schur complement gives strict negative definiteness of the full quotient Hessian. At the stationary tie the loss minus v equals 2t^2 times lambda minus the quotient (with the difference taken before multiplication), so its Hessian is positive definite there. The stationary symmetric orbit continues analytically. Its loss equals v exactly at lambda=M(S) near the crossing.

Any other global minimizing sequence approaching this tie must accumulate on an axis by compactness. For t tending to zero, the normalized slopes are bounded uniformly near Sx by the strict localization inequalities above. Since lambda tends to u(Sx), the unique two-sign leading optimum forces negative interference and the interior slopes from corrected-local-bifurcation.md. The slope Hessian is positive definite, and the weak optimal bias is fully active. Eliminate the two slopes analytically from the scaled reconstruction (E-v)/t^2 by the implicit function theorem. Its expansion is -2u(S)+c3(S)t+O(t^2). Here c3(Sx)>0 by the unique cubic zero and the strictly positive half-slice value. Positive-t stationarity after restoring the penalty is therefore equivalent locally to lambda=u(S)-3c3(S)t/4+O(t^2). This gives exactly one possible small branch for lambda<u near the crossing and none for lambda>=u. Its loss for delta=u-lambda>0 is

    L_small-v = -32 delta^3/(27 c3(S)^2) + O(delta^4),

by substitution of t=4 delta/(3c3)+O(delta^2). The analytic formulas extend through delta=0 for the purpose of the implicit function theorem. Only t>0 represents the physical small branch. Compactness and the two local uniqueness arguments exclude additional global orbits in a sufficiently small neighborhood.

Let r(S)>0 be the symmetric interference at its tie M(S). The symmetric loss has lambda derivative 2r(S)^2 there. The derivative of its loss minus the small-branch loss stays strictly positive nearby since that derivative is twice the difference of squared interferences. The analytic equality of the two branch losses defines a unique curve by the implicit function theorem. For S<Sx the small branch is below v at M while the symmetric branch ties v there. Hence their exchange lies strictly below M. More precisely, writing Delta=u(S)-M(S) on that side,

    M(S)-T(S) = 16 Delta^3/(27 r(S)^2 c3(S)^2) + O(Delta^4).

This follows by Taylor expansion of the two losses at M and the nonzero difference derivative 2r(S)^2+O(Delta^2). It gives the orientation of the exchange and a positive cubic separation. For S>=Sx, M>=u; the symmetric branch beats the axis below M. Where the small branch exists the symmetric-minus-small difference is nonpositive at its endpoint u and strictly increasing in lambda, hence strictly negative on the lower side. This proves the local counts on both sides, including the common endpoint S=Sx.
