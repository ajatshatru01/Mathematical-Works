# Second-order disappearance threshold at equal importance

**Verified analytic theorem.** With q=1-S and I=1,

    lambda_c = q/3 - 3q^2/4 + o(q^2).

The matching lower bound comes from the fixed-ratio trials in milestone-4-sparse-interior.md. Here is a uniform upper bound, including ratios tending to zero at arbitrary rates.

Take any sequence q tending to zero and non-axis minimizers at disappearance. They exist by the jump theorem. Write a>=c for the squared weights, t=sqrt(ac) and b_a,b_c for the corresponding biases. By the sparse jump-size theorem a tends to one, c and t tend to zero, and c/t tends to zero. The sign is negative. The global axis upper bound and the fixed-ratio lower bound give 0<=v-lambda_c=O(q^2).

Let H_x(b) be the one-feature reconstruction loss at signal x and bias b, and m_x its minimum over b. Define the nonnegative excess for output x by

    Delta_x = (1-q)[H_x(b_x)-m_x]
              + q integral_0^1 [H_x(b_x-ty)-m_x] dy.

The sum of the two excesses is v-2 lambda_c t^2-m_a-m_c. For a<=1, the scalar minima give exactly

    Delta_a+Delta_c+v(a+c-1)^2 = 2(v-lambda_c)t^2.

For a>1, m_c=v(1-c)^2 and c<=t^2 give

    Delta_a+Delta_c+m_a <= 2(v-lambda_c)t^2.

Consequently each excess is O(q^2 t^2). Also |a-1|=o(t). For a<=1 this follows from |a+c-1|=O(sqrt(q)t) and c=o(t). For a>1 use m_a=q(a-1)^2/[3(a+1)^2] and a tending to one. In both cases m_a=o(qt^2).

**Strong output.** The first term in Delta_a gives H_a(b_a)=o(qt^2). This forces b_a/t to tend to zero. Indeed on the uniform target interval [1/2,1], an intercept with |b_a|>=epsilon t produces error at least epsilon t/2 in absolute value for small q: on the active part use |a-1|=o(t), and on the inactive part the target itself is at least 1/2. The resulting contribution to H_a would be at least q epsilon^2 t^2/8. Now fix any delta>0 and restrict the uniform target to [delta,1]. Its output stays active uniformly for y in [0,1]. The error divided by t is -y+o(1) uniformly. Subtract m_a=o(qt^2) inside the integral defining the excess. After integration and then letting delta tend to zero, this gives

    liminf Delta_a/(q^2 t^2) >= 1/3.

**Weak output.** Here c<1 eventually, the scalar minimizing bias is b0=q(1-c)/2, and b_c>b0 by the opposite-sign bias theorem. At a nonnegative intercept H_c(b)-m_c=(b-b0)^2. The first term of the excess therefore yields b_c=b0+O(qt).

In fact t/q tends to infinity. Otherwise pass to a subsequence with t<=Cq for a fixed positive C. Choose a fixed interval [eta,2eta] inside (0,1) with 2eta C<1/4. The shifted bias stays positive on that interval. Its distance from b0 is at least eta t/2 for small q, so Delta_c is at least q eta^3 t^2/4, contradicting Delta_c=O(q^2t^2). Thus b_c/t tends to zero. Since c/t also tends to zero, the weak output is dead for every target when y>=(b_c+c)/t, an interval whose length tends to one. On this interval

    H_c(b_c-ty)-m_c = q/3-v(1-c)^2
                      = q^2/4 + v(2c-c^2).

Keeping the second term, using c/t^2=1/a tending to one and v/q tending to 1/3, gives

    liminf Delta_c/(q^2 t^2) >= 2/3.

Adding these lower bounds and applying the excess budget yields liminf (v-lambda_c)/q^2 >= 1/2. Since v=q/3-q^2/4, this is the required upper estimate. The lower estimate has the same coefficient. The argument also proves t/q tends to infinity for every choice of non-axis threshold winner, although t itself tends to zero.

## Threshold multiplicity and the next term (verified)

For all sufficiently small positive q the threshold has precisely eight configurations: the four axes and a single four-element asymmetric orbit. For the latter, write d=sqrt(c/a). Then

    d = (6q)^(1/3) + O(q^(2/3)),
    lambda_c = q/3 - 3q^2/4 - 6^(1/3) q^(7/3)/16 + O(q^(8/3)).

To localize the chart, retain the discarded q^2/4 in the dead weak-output term. After dividing the excess by q^2 t^2 this contributes (1-o(1))q/(4t^2) in addition to the lower bound tending to 2/3. The two output bounds already exhaust the budget, hence q/t^2 tends to zero. In particular c/q tends to infinity. If a>=1 the budget also gives v c^2 <= 2(v-lambda_c)t^2 by expanding m_c and using t^2>=c. This would force c=O(q), so eventually a<1. The strong bias is now positive. With b0a=q(1-a)/2, its no-interference term yields |b_a-b0a|=O(qt), hence b_a/q tends to zero. From the weak estimate b_c/q tends to 1/2. Thus the strong chamber is (++-+) and the weak chamber (++--), with strict corner signs.

Normalize the total squared weight k=a+c to one and denote the normalized coefficients by A0=1/(1+d^2), C0=d^2 A0, T=d A0. Write the normalized biases as qy and qz, so y=b_a/(kq) and z=b_c/(kq). Every threshold winner satisfies (d,e,y,z) tending to (0,0,0,1/2), with e=q/d^2. The scale-maximized quotient Q uses the moment formula in milestone-4-sparse-exchange.md. At a global tie the physical scale must maximize that quotient and the scale is unique. Define P=T^2(Q-q/3)/q^2.

The exact chamber moments give the following identity with R real analytic near (0,0,0,1/2):

    P = T^2 K(d) - [(y-C0/2)^2+(z-A0/2)^2]/2 + d^2 e R(d,e,y,z),
    R(0,0,0,1/2) = -1/8,
    K(d) = (3d^3-4d^2-d-18)/24.

Replay check_sparse_threshold_chart.py. It subtracts the leading moments before division and verifies the remaining rational denominators are nonzero at the limiting point. The bias Hessian at the limiting point is minus the identity. The implicit function theorem therefore gives unique analytic stationary biases near this point. They differ from (C0/2,A0/2) by d^2 e times analytic functions, by the exact bias equations. Substituting in P and dividing by T^2 gives the profiled second coefficient F=(Q-q/3)/q^2=K(d)+e H(d,e), where H is analytic and H(0,0)=-1/8.

At fixed q a threshold winner must be stationary in the interior ratio d. Since e=q/d^2, the equation is d F_d-2e F_e=0. At the origin its linear part is -d/24+e/4. The implicit function theorem gives exactly one nearby stationary curve e=d/6+O(d^2). On its positive part q=d^2 e(d) is strictly increasing, by differentiating the analytic expansion. It has precisely one local inverse in positive d. Every sequence of global threshold winners enters this neighborhood, and existence supplies a winner for each sufficiently small q. Hence all such winners have the same ordered ratio, biases and scale. Swap and simultaneous sign reversal give the four non-axis configurations. Finally F=-3/4-d/16+O(d^2) on this curve, proving the stated expansion. The proof gives no explicit upper cutoff on q.
