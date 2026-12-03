# Scalar reduction: chamber monotonicity, a global threshold bound, and the sparse limit

Date: 2026-11-27. Status: `verified` by the analytic proofs below and independent exact identity checks in `experiments/verify_scalar_reduction.py`. These results do not assert the complete phase diagram. They supersede the previous unverified status of M-ppmp and the sparse-limit claim. They are not claimed as complete Lean formalizations.

## Definitions and dependencies

Fix S in (0,1), q=1-S, mu=q/2, v=q/3-q^2/4. X and Y are independent with law S delta_0+q Uniform[0,1]. For alpha>0 let

H_alpha(s)=E[(X-(alpha X+s)_+)^2],

h_alpha(s)=E[((alpha-1)X+s) 1_{alpha X+s>0}].

Write G(alpha,beta,b)=F_S(alpha,-beta,b)=E[H_alpha(b-beta Y)] for beta>0. Partial derivatives in beta below hold alpha and b fixed. No differentiability or uniqueness of the optimizing bias as a function of beta is assumed.

Dependencies: scalar calculation -> single sign change -> stationary-bias cross-weight derivative; scalar minimum -> global penalty bound; global penalty bound + explicit witnesses -> sparse threshold limit. None uses sign elimination or the proposed three-chamber classification.

## T1. Exact scalar minimum and residual sign (`verified`)

H_alpha is continuously differentiable, H_alpha'=2h_alpha, and

    h_alpha(s) = 0                                      if s <= -alpha,
                 q(alpha+s)[alpha(alpha-1)+(alpha+1)s]
                   /(2 alpha^2)                        if -alpha < s < 0,
                 s+(alpha-1)mu                         if s >= 0.

The formulas match at -alpha and 0. The atom at X=0 contributes S(s_+)^2 to H and therefore S s_+ to h, which is already included in the last branch. There is no derivative jump in H at either interface.

Define

    s0=(1-alpha)mu                         for 0<alpha<=1,
    s0=-alpha(alpha-1)/(alpha+1)            for alpha>1.

Then h is strictly negative on (-alpha,s0), zero at s0 and on (-infinity,-alpha], and strictly positive on (s0,infinity). Thus H has a unique global minimizer s0. Its value is

    f(alpha)=(1-alpha)^2 v                 for 0<alpha<=1,
    f(alpha)=q(alpha-1)^2/[3(alpha+1)^2]    for alpha>1.

Proof: integrate the residual over x in (max(0,-s/alpha),1), add the atom, and factor. The sign statements follow from the displayed factors. Integrating the squared error at s0 gives f. The plateau H=q/3 lies strictly above f; for alpha<=1 this follows from f<=v<q/3, and for alpha>1 from (alpha-1)/(alpha+1)<1. This also checks uniqueness rather than merely stationarity. At alpha=0 the best constant reconstruction is mu and the optimum is v.

In particular, for arbitrary signed beta and any b,

    F_S(alpha,beta,b) >= f(alpha) >= v(1-alpha)_+^2.

This follows simply by conditioning on Y and applying the scalar minimum pointwise. For alpha>0 and beta nonzero the first inequality is strict: equality would require b+beta Y=s0 almost surely, impossible because Y has a nondegenerate continuous component. At alpha=0 the second bound follows from independence of X and Y and the conditional-variance identity.

## T2. All nondead stationary biases have positive noise derivative (`verified`)

For every alpha>0 and beta>0, if b> -alpha and partial_b G(alpha,beta,b)=0, then

    partial_beta G(alpha,beta,b)>0.

This is stronger than M-ppmp: it holds for every alpha>0 and every activation chamber, including chamber interfaces. Every globally optimal bias satisfies b> -alpha and hence the theorem applies to it.

Proof of the derivative assertion:

1. Differentiating E[H_alpha(b-beta Y)] is legitimate because Y is bounded and H_alpha is C1 with bounded derivative on each relevant compact interval. Thus G_b=2E[h(b-beta Y)] and G_beta=-2E[Y h(b-beta Y)].
2. If -alpha<b<=s0, all residuals are nonpositive and a positive-measure interval of Y near zero gives a strictly negative residual. Therefore G_b<0. If b>=s0+beta, all residuals are nonnegative and an interval gives strictly positive residual, so G_b>0. Stationarity therefore forces s0<b<s0+beta.
3. Set y0=(b-s0)/beta in (0,1). If y<y0, then h(b-beta y)>0; if y>y0, then h(b-beta y)<=0. Consequently (y-y0)h(b-beta y)<=0 everywhere. At Y=0, which has mass S>0, the product is -y0 h(b)<0.
4. Stationarity removes the y0 term:

       G_beta = -2E[(Y-y0)h(b-beta Y)] >= 2S y0 h(b)>0.

To check the global-bias qualification: b<=-alpha makes the reconstruction identically zero, with loss q/3. Choose b=-alpha+epsilon with 0<epsilon<min(alpha/2,1). Then every active prediction lies in (0,epsilon), and activity implies X>1-epsilon/alpha>1/2. Hence every active prediction is strictly between 0 and 2X and improves the squared error; there is a positive-measure active event at Y=0. Thus G<q/3 for this choice, excluding the dead plateau from global minimizers. The existence of an optimal bias follows by continuity, growth as b tends to +infinity, and constancy on the left plateau.

Cold boundary checks: alpha=1 has s0=0 and the middle residual is strictly negative; b=0 or b=beta causes no derivative ambiguity; alpha>1 uses a negative s0 but the same sign-change proof. The proof uses fixed-b derivatives, so it does not silently invoke the envelope theorem at a nonunique optimizer.

## T3. A global finite disappearance bound (`verified`)

Additional consequence of T2 (`verified`): the analogous derivative with respect to positive noise amplitude in F(alpha,+beta,b) is also strictly positive at every nondead stationary bias. Indeed b<s0<b+beta, set y0=(s0-b)/beta, and use E[h]=0 to obtain 2E[Yh]=2E[(Y-y0)h]>0. The integrand is nonnegative by the single sign change, and strictly positive on an interval near Y=1. At a non-axis global network minimum both coordinate biases are nondead (each coordinate error is at most v<q/3 after importance normalization). Scaling either nonzero weight and applying network stationarity then forces the fixed-b, fixed-cross-weight signal derivatives F_alpha of both coordinates to be strictly negative. This is a necessary condition for either sign of the weights; it does not alone exclude a chamber.

For all S in (0,1), I>0 and lambda>=min(1,I)v, the only global minimizers are the optimal axis configurations.

Normalize 0<I<=1 using feature swap. Put a=w1^2, c=w2^2 and A=Iv. T1 gives, for either sign of w1*w2,

    L >= v[(1-a)_+^2+I(1-c)_+^2] + 2 lambda ac.

Set A0=min(a,1), C0=min(c,1). At lambda>=Iv, the right side is at least

    v[(1-A0)^2+I(1-C0)^2+2I A0 C0]
      = Iv + v[(1-A0-I C0)^2+I(1-I)C0^2] >= Iv.

The axis attains Iv. If ac>0, both coordinates have nonzero cross-weight and T1's first inequality is strict, so L>Iv even at lambda=Iv. Thus only the optimal axes minimize. For I<1 these are (w1,w2,b1,b2)=(+/-1,0,0,mu); for I=1 add (0,+/-1,mu,0). For I>1 apply the exact duality L_{I,lambda}=I L_{1/I,lambda/I} after swapping coordinates.

This establishes finiteness of the disappearance threshold without assuming negative cross-weights or any chamber restriction.

## T4. Exact sparse-limit threshold (`verified`)

Define lambda_c(S,I) as the supremum of positive lambda for which the global minimum is strictly below min(1,I)v, with value zero if this set is empty. Because the penalty is nonnegative and the axis value is constant, this set is an initial interval (possibly empty). Existence of global minimizers for positive lambda was established separately. This definition allows non-axis/axis coexistence at the endpoint.

Then, for every fixed I>0,

    lim_{S->1-} lambda_c(S,I)/(1-S) = min(1,I)/3,
    lim_{S->1-} lambda_c(S,I)/(min(1,I)v(S)) = 1.

Proof for 0<I<=1: T3 gives lambda_c<=Iv, hence limsup lambda_c/q<=I/3. For the lower bound take explicit weights w1=1, w2=-sqrt(d), biases b1=b2=0, with 0<d<=1. The atom contributes zero. The single-continuous events contribute q(1-q)I(1-d)^2/3. On the double-continuous event each prediction lies between zero and its target, so its combined squared error integral is at most (1+I)/3. Consequently its reconstruction loss E0 satisfies

    E0 <= q(1-q)I(1-d)^2/3 + q^2(1+I)/3.

The penalty is 2 lambda d. Thus, whenever the following bound is positive,

    lambda_c >= [Iv-q(1-q)I(1-d)^2/3-q^2(1+I)/3]/(2d).

Choose d=sqrt(q). Dividing this explicit bound by q gives I/3+O(sqrt(q)); the exact expression is checked in verify_scalar_reduction.py. It is positive for sufficiently small q, and its limit is I/3. This proves the matching liminf, including I=1 without dividing by a degenerate stationary-branch denominator. Feature swap gives the result for I>1. Finally v/q tends to 1/3, proving the second limit.

No optimizer compactness uniform in q, no assumption b_i=O(q), and no numerical asymptotic extrapolation is used: the upper bound is global and the lower bound uses explicit feasible points.

## What these theorems do not yet prove

The full global phase diagram remains `unverified`. T2 closes M-ppmp, but the claimed implication from chamber derivatives to the entire three-chamber restriction still needs a complete proof including boundaries and orientation. Positive-sign elimination, exact internal phase comparisons, critical root selection and all coexistence cases remain separate obligations. T3 is an upper bound on lambda_c, not its exact value at finite S.
