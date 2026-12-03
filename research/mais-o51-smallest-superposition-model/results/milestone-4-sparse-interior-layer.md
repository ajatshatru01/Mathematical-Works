# Selection of the sparse minimizer on the second-order penalty scale

**Verified analytic theorem.** Fix equal importance, put q=1-S and set lambda=q/3+Lq^2 with L fixed. For all sufficiently small positive q:

| L | Global configurations |
|---|---|
| L < -25/24 | Exactly two, the symmetric opposite-sign orbit |
| -25/24 < L < -3/4 | Exactly four, one asymmetric opposite-sign orbit |
| L >= -3/4 | Exactly four axes |

At L=-25/24 the ordered absolute weight ratio tends to one. The finer expansion in milestone-4-sparse-full-rays.md proves this exact line has two symmetric winners for sufficiently small q. The conclusions on the two open non-axis intervals are uniform when L ranges over a compact subset of either interval. The result at L=-3/4 uses the strictly negative term of order q^(7/3) in milestone-4-sparse-boundary-layer.md.

In the asymmetric interval the limiting ordered ratio d is the unique root in (0,1) of

    L = -(3d^4+3d^3+19d^2+39d+36)/(48(1+d)).

The limiting squared weights are 1/(1+d^2) and d^2/(1+d^2). Thus the asymmetric limit varies continuously from equal magnitudes to an axis across the second-order penalty interval.

## Compactness and the reduced objective

Write a>=c for the squared weights, t=sqrt(ac), k=a+c and d=sqrt(c/a) for a non-axis point. The global axis value is v. The uniform weight bound in milestone-4-upper-rays.md ensures compactness as q tends to zero. Pass to a subsequence of winners. Since lambda/q tends to 1/3, the leading-order scalar lower bounds used in milestone-4-sparse-interior.md force k to tend to one: on [0,1]^2 their sum with the penalty, divided by q, tends to [1+(a+c-1)^2]/3. Clipping a limiting coefficient above one down to one would strictly lower the bound. The axis attains the limiting value 1/3, so every limiting coefficient is in [0,1] and their sum is one.

At d tending to zero, (J-v)/q^2 has nonnegative lower limit. Indeed for c<=a<=1, the scalar bounds give J-v>=v(k-1)^2+2(lambda-v)t^2. For a>=1 and c<=1 use the weak scalar bound alone and t^2>=c to give J-v>=2(lambda-v)t^2. Along this subsequence t tends to zero and (lambda-v)/q^2 stays bounded. This estimate also includes the axes at their optimal value.

On a compact ratio interval away from zero, both limiting signals are strictly between zero and one. Both physical biases are positive at an optimizer. Each tends to zero from the double atom. In fact b_i/q tends to (1-a_i)/2 using the *limiting* signal a_i. To see this, divide the scalar bias stationarity equation by two. The double atom contributes (1-q)^2 b_i. The target-only event contributes q(1-q)[(a_i(q)-1)/2+b_i]. The interfering-only event is O(q b_i^2/t), and the double-uniform event is O(q^2) uniformly here. These bounds first give b_i=O(q) and then the limit.

Normalize the weights and biases by k and let T=d/(1+d^2). At any positive physical scale, the axis-improvement quotient (v-reconstruction)/(2t^2) is at most its maximum Q over scale with that normalized shape. The moment expansion in milestone-4-sparse-interior.md gives

    Q = q/3 + q^2 K(d) + o(q^2),   K(d)=(3d^3-4d^2-d-18)/24.

Its hypotheses hold along the present sequences by the bias limits just proved. It extends to d=1 from below by continuity of the double-uniform moments. Thus the lower limit of (J-v)/q^2 is at least Phi_L(d)=2T^2[L-K(d)] at the limiting ratio. Conversely at each fixed d>0 choose normalized biases q(1-a_i)/2 for the normalized signals, then the scale maximizing Q. This scale tends to one since the leading target cross moment and 2q/3-v are both q/3. The comparison achieves the same second coefficient. At d=0 take the axes. Hence the minimum of Phi_L on [0,1] is the limiting scaled optimal value and every limiting ratio minimizes it.

## Exact minimization and finite-q uniqueness

On 0<d<1 the derivative of Phi_L has the sign of L-W(d), where W is the rational function displayed in the theorem. Its derivative is

    -(9d^4+18d^3+28d^2+38d+3)/(48(1+d)^2).

It decreases strictly from -3/4 to -25/24. Consequently Phi_L has a unique strict interior minimum if -25/24<L<-3/4, and a unique minimum at one if L<=-25/24. These minima have strictly negative value for L<-3/4. The interior minimum has positive second derivative. For L<-25/24 the minimum at one also has positive second derivative: (T^2)' vanishes there with strictly negative derivative and L-W(1)<0. The symbolic identities replay in check_sparse_jump_limit.py.

For clarity, positive limiting curvature here implies uniqueness at small q because the *derivatives* of the reduced objectives converge as well. Use coordinates (k,d,beta_1,beta_2), with physical biases q beta_i, around the limiting optimum. Both beta limits are strictly positive. In this neighborhood the objective is

    J = q[1+(k-1)^2]/3 + q^2 G_q(k,d,beta_1,beta_2).

G_q converges with its derivatives through order two on a closed neighborhood. In the event decomposition the double atom and target-only terms are polynomials there; the interfering-only integral equals (q beta_i)^3/(3t). The double-uniform integral is jointly C^2, including at a corner crossing: the truncated-power loss terms have exponents at least three and the denominators involve only nonzero signals and interference. Its derivatives with respect to the rescaled biases include the appropriate factors of q. The limiting dependence on the two beta variables is the sum of beta_i^2+(a_i-1)beta_i plus a bias-independent term, with a_i the physical squared signals at k,d. Its beta Hessian is 2 times the identity.

The equations for scale and biases, divided respectively by q and q^2, have an invertible block triangular Jacobian at q=0 (scale diagonal 2/3, bias block 2I). They therefore have a unique local solution for each nearby d and small q, with first derivatives converging to those of the limiting solution. Equivalently one may use the parameter-dependent implicit function theorem with continuous parameter q and continuous first derivatives in the unknowns. The optimized d derivative divided by q^2 is the partial derivative of G_q in d, since the leading term is independent of d. Its derivative converges to the second derivative of the limiting reduced function. At k=1 that function, after subtracting the axis coefficient, is Phi_L: the scale that optimizes the quotient for fixed normalized biases is 1+O(q) by the moment expansion and changes no second coefficient. The minimizing limiting biases are exactly the trial biases used above.

It follows that the reduced loss is strictly convex near the limiting ratio for small q. At one, extend d across one by swapping the two signals; the same C^2 argument applies and interchange symmetry gives the stationary point at d=1. At an interior ratio, existence plus localization gives the unique stationary minimum. All global configurations lie in these neighborhoods up to symmetries by compactness and uniqueness of the limiting ratio. This proves the exact orbit counts. The compact-subinterval statements follow by applying the argument to arbitrary convergent subsequences of L in the relevant compact set.

## Uniform continuation up to actual disappearance (verified)

Fix -25/24<L0<-3/4. For all sufficiently small q the entire interval

    q/3+L0 q^2 <= lambda < lambda_c

has precisely four asymmetric minimizers. At its upper endpoint there are eight configurations. In particular an additional exchange cannot hide in a shrinking interval immediately below disappearance.

Only sequences with L tending to -3/4 from below require a further argument. On these sequences the limiting Phi has its unique minimum at zero, so d tends to zero and a tends to one. Non-axis existence below threshold and monotonicity of every optimal interference give t at least the non-axis threshold interference, which is asymptotic to (6q)^(1/3). Therefore d>=c0 q^(1/3) for some constant c0>0, and the physical weak signal c=t^2/a satisfies c/q tending to infinity. Applying the two-output excess budget from the threshold proof with J<=v still gives Delta_a+Delta_c=O(q^2 t^2). If a>=1 then v c^2<=2(v-lambda)t^2, contradicting c/q tending to infinity. Thus eventually both physical biases are positive and the normalized biases (y,z) tend to (0,1/2) by the same no-interference event estimate as at threshold. The weak chamber is (++--) and the strong chamber (++-+).

Use the normalized scale and analytic quotient chart of milestone-4-sparse-boundary-layer.md. At fixed biases the scale-minimized loss obeys the exact identity

    (J-v)/(2q^2) = Z [T^2(L-K(d)) + |xi|^2/2 - q R],
    Z = (2q/3-v)/(A+2 lambda T^2),

where xi=(y-C0/2,z-A0/2). In the variables (d,e=q/d^2,y,z,L), Z=1+q times an analytic function: A/q=(A0^2+C0^2)/3+q A1 with A1 analytic in this chart and A0^2+C0^2+2T^2=1. The bias Hessian at the limiting point is the identity. The nearby stationary biases are unique analytic functions and xi is q times an analytic function by their equations. After substituting them, the scaled excess is

    F = T^2(L-K(d)) + q H(d,e,L),

with H analytic near (0,0,-3/4). At fixed q and L divide its total d derivative by d and set w=q/d^3. The result, uniformly for bounded w, is

    F'(d)/d = 2(L+3/4) + d/8 + d^2 E(d,w,L).

Here E and its first derivatives are bounded: substitute e=wd into the analytic H and use q H_d/d - 2q e H_e/d^2 = d^2(w H_d-2w^2 H_e). The leading terms follow from T=d/(1+d^2) and K'(0)=-1/24. Differentiating at fixed q, where w'=-3w/d, gives (F'/d)'=1/8+O(d)>0 on the entire interval between any two putative winning ratios (w is bounded there by the lower ratio bound). Thus there is at most one positive stationary winner in this neighborhood. Global existence and the four symmetries conclude the uniform statement.

## First loss of global symmetry (verified)

For every fixed epsilon>0, all positive penalties up to q/3+(-25/24-epsilon)q^2 have exactly the symmetric orbit for sufficiently small q. In particular the infimum positive penalty admitting an asymmetric non-axis global winner satisfies

    lambda_break = q/3 - (25/24)q^2 + o(q^2).

To prove the uniform lower side, consider any contrary sequence. A limit of lambda/q strictly below 1/3 is covered by milestone-4-sparse-interior.md. If lambda/q tends to 1/3 and L stays bounded below, pass to a subsequence and use the compact-subinterval theorem above. It remains to treat lambda/q tending to 1/3 with L tending to minus infinity. Write h=q/3-lambda, so q^2=o(h) and h=o(q). The leading compactness argument again gives k tending to one. The scalar bounds give J-v>=2(lambda-v)t^2 when the smaller signal is at most one, which holds eventually. The symmetric trial k=1, d=1, biases q/4 has J-v=-h/2+O(q^2). Therefore liminf t^2>=1/4, which forces a and c to tend to 1/2 and d to one. Bias stationarity gives beta_i tending to 1/4 as above.

Near this limit the objective is q[1+(k-1)^2]/3 - 2h k^2 T^2 + q^2 G_q, now taking G_q at L=0. The C^2 bounds above are uniform. Eliminate the two biases first using their positive limiting Hessian in G_q. This leaves uniformly bounded second derivatives for its reduced contribution. The scale second derivative is 2q/3+O(h+q^2) and the scale-ratio mixed derivative is O(h+q^2). Thus eliminating the scale changes the ratio second derivative by O((h+q^2)^2/q)=o(h). The ratio second derivative divided by h tends to -2(T^2)''(1)>0 on any neighborhoods shrinking to the limit. Strict convexity and feature interchange give the unique symmetric orbit. This completes the lower-side uniformity. The opposite bound for the infimum follows by fixing any L strictly between -25/24 and -3/4 and using the verified asymmetric interior theorem, then taking L down to -25/24. The single exchange inside this neighborhood and its cubic correction are proved in milestone-4-sparse-full-rays.md.
