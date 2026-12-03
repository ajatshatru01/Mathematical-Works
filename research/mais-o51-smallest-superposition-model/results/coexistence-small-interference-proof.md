# A two-sign small-interference exclusion at S=3/5

Date: 2026-11-30. Status: verified, exact computational certificate with the analytic dependencies stated below. This does not yet prove global axis/non-axis coexistence.

For S=3/5, I=1 and lambda>=333/10000, no non-axis global minimizer has 0<|w1*w2|<=1/1024. Both interference signs and activation interfaces are included. The axes remain feasible with loss v=7/75.

Write q=2/5, mu=1/5, t=|w1*w2|, a=max(w1^2,w2^2)>=t, c=t^2/a, and z=epsilon*t with epsilon in {-1,1}. Feature-swap symmetry permits this orientation. Let tau=1/1024 and suppose, for contradiction, that an oriented global minimizer has 0<t<=tau and total loss at most v. Reconstruction losses and regularization are nonnegative. Use the scalar lower bound and interference monotonicity from scalar-reduction-theorems.md, and the global opposite-sign and competitive positive-sign bias-uniqueness results in that document and positive-sign-bias-structure.md.

If a<=3/4, the first reconstruction loss is at least v/16, while c<=t gives a second loss at least v*(1-tau)^2. Their sum exceeds v. If a>=5/4, the first loss is at least q/243 and c<=4*tau^2/5, so the sum is at least q/243+v*(1-4*tau^2/5)^2>v. Consequently 3/4<a<5/4 and c<=4*t^2/3.

The second loss is at least v*(1-c)^2. Thus the first loss F1<=2*v*c<=K*t^2, where K=8*v/3. For a<=1 its scalar lower bound is v*(a-1)^2. For a>=1 it is q*(a-1)^2/(3*(a+1)^2)>=16*q*(a-1)^2/243. In both cases the checked rational constants give |a-1|<4*t. Put a=1+k*t, with -4<=k<=4.

For b1>=0, the atom X=Y=0 contributes S^2*b1^2, and K<S^2 implies b1<t. For b1<=-a/2, the event Y=0, 0<=X<=1/2 alone contributes S*q/24>K*tau^2, a contradiction. Hence b1>-a/2. On Y=0, 1/2<=X<=1 the output is active, and Jensen's inequality gives

    F1 >= (S*q/2) * ((3/4)*(1-a)-b1)^2.

Since 2*K/(S*q)<4 and |a-1|<4*t, this implies b1>-5*t. Put b1=h*t, with -5<=h<=1. These deductions apply to either interference sign.

The second coordinate has a fully active stationary bias b2=mu*(1-c-epsilon*t). Indeed its smallest preactivation is positive because mu*(1-4*tau^2/3)-(1-mu)*tau>0. Its reconstruction loss is v*((1-c)^2+t^2)<v: after dividing the difference by v*t^2, use a<5/4 and a>3/4 to bound it above by -3/5+(16/9)*tau^2<0. Opposite-sign nondead bias uniqueness identifies this as the optimal bias when epsilon=-1. When epsilon=+1, the competitive-sublevel bias theorem does the same: this stationary point lies below v and in the upper bias region. Thus any assumed global minimizer must use this b2.

The first coordinate's corners a+b1 and a+epsilon*t+b1 are strictly positive, since 1-10*tau>0. The remaining corners b1=h*t and b1+epsilon*t=(h+epsilon)*t give precisely these closed cases:

| epsilon | chamber | h interval |
|---|---|---|
| -1 | -+-+ | [-5,0] |
| -1 | ++-+ | [0,1] |
| +1 | -+-+ | [-5,-1] |
| +1 | -+++ | [-1,0] |
| +1 | ++++ | [0,1] |

For each case the checker independently reconstructs the exact chamber loss F1 from the truncated-power identity and the polynomial

    N(k,h,t) = (1+k*t)^3 *
       [F1 + v*((1-t^2/(1+k*t))^2+t^2)
        + (333/5000)*t^2 - v] / t^2.

Cancellation yields a polynomial over the rationals, with no pole at t=0. Its denominator before multiplication is positive because 1+k*t>=1-4*tau>0. The certificate covers each closed box k in [-4,4], h in the indicated interval, t in [0,tau] using rational midpoint subdivisions. All Bernstein coefficients at each terminal box are strictly positive. The Bernstein basis is nonnegative and sums to one, so these coefficients prove N>0 everywhere, including all interfaces and t=0. There are 28 terminal boxes in total. The corresponding original loss exceeds v for every t>0 at lambda=333/10000, and hence for every larger lambda. This contradicts the assumed global minimizer.

Reproduce with `python experiments/check_coexistence_tail.py` and `python experiments/test_coexistence_tail.py`. The checker imports no search generator. Tests reject a missing sign, an unjustified positivity leaf, and an altered regularization bound; they also compare exact de Casteljau subdivision against direct polynomial substitution, and reject boundary zeros. This is a local-in-interference exclusion theorem; coverage for t>tau is a separate obligation.
