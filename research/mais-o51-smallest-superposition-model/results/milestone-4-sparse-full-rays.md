# Complete phase sequence for sufficiently sparse equal-importance inputs

**Verified analytic theorem.** There exists q0>0 such that for every 0<q=1-S<q0 and every positive penalty the following is the complete list. The two boundaries are the unique symmetry exchange T and global disappearance lambda_c.

| Penalty | Globally minimizing configurations |
|---|---|
| 0 < lambda < T | 2 symmetric |
| lambda = T | 2 symmetric and 4 asymmetric |
| T < lambda < lambda_c | 4 asymmetric |
| lambda = lambda_c | 4 asymmetric and 4 axes |
| lambda > lambda_c | 4 axes |

The thresholds satisfy

    T = q/3 - 25q^2/24 + 141q^3/64 + O(q^4),
    lambda_c = q/3 - 3q^2/4 - 6^(1/3) q^(7/3)/16 + O(q^(8/3)).

In particular the exact line lambda=q/3-25q^2/24 is on the symmetric side for small q. The proof gives an eventual interval, without a numerical value of q0.

## Two analytic continuations at the symmetry transition

By milestone-4-sparse-interior-layer.md only sequences with L=(lambda-q/3)/q^2 tending to L0=-25/24 need further analysis. All minimizing squared weights approach (1/2,1/2) and both physical biases divided by q approach 1/4. Use the signed imbalance u=(a-c)/(a+c), orient u>=0, and write k=a+c. The normalized signals are (1+u)/2 and (1-u)/2 and normalized interference T0=sqrt(1-u^2)/2. In this neighborhood the strong output has chamber (++-+). The weak output is in (++-+) or (++--) depending on its signal-plus-interference corner. Call their analytic continuations the common and mixed objectives.

In either extension eliminate k and the two rescaled biases as in the interior-layer proof. This gives analytic scaled losses F=(J-v)/q^2 in (u,q,L) near (0,0,L0): the chamber formulas are rational in signal, interference, bias and q, with nonzero signal and interference denominators here, and the scaled scale/bias Jacobian at q=0 is invertible. Write F_c and F_m for the two resulting functions. At u=0 the common stationary scale and biases are symmetric; by feature swap F_c is even throughout its analytic extension. For the actual piecewise objective the nuisance stationary point is locally unique as well. The physical objective and its first two derivatives match on the weak corner (the crossing double-uniform corner gives truncated powers of order at least three). At fixed q>0 this yields matching nuisance solutions and first derivatives in u, and matching reduced F, F' and F'' at the interface. Alternatively apply the locally invertible scaled nuisance equations on each side and glue their solutions where the corner vanishes.

More explicitly, along the common stationary nuisance solution the weak corner equals q beta_weak+k[(1-u)/2-T0]. At u=0 it is positive, and its derivative tends to -1/2 near the limit. It has a unique zero u_i=q/2+O(q^2) for L near L0 (the leading bias at u=0 is 1/4 for all such L). The same monotonicity holds for the mixed continuation. They coincide at that zero by local uniqueness and matching equations, so the common sheet is physical for u<=u_i and the mixed sheet afterwards.

## Curvature and crossing orientation

At q=0 each continuation has leading reduced value 2T0^2(L-K), using its corresponding double-uniform moment formula. With d=sqrt((1-u)/(1+u)), the mixed K is the cubic in milestone-4-sparse-interior-layer.md. The common continuation gives

    K_c = (d^6-4d^4-14d^3-4d^2+1)/(24 d^3).

In particular

    F_c(u,0,L) = F_c(0,0,L) -(24L+25)u^2/48 -19u^4/192 + O(u^6).

The even analytic function F_c is strictly concave as a function of u^2 in a fixed neighborhood of the transition. No positive interior imbalance on this sheet can minimize. At u_i a stationary point would also have negative u curvature by the same concavity and u_i>0, excluding an interface winner. On the mixed sheet the u^3 coefficient of F_m(u,0,L0) is strictly positive by the exact cubic K. Therefore F_m''' is strictly positive throughout a fixed neighborhood. Its first derivative is strictly convex, giving at most one interior local minimum. Any such minimum has F_m''>0: a stationary zero of F_m'' with F_m'''>0 is a stationary inflection. These statements are for the profiled physical loss wherever the corresponding chamber is feasible.

At any symmetric/asymmetric tie in this neighborhood the asymmetric physical interference is strictly smaller. In fact on each analytic nuisance branch k=1+q times an analytic function, so k'' in u is O(q). The physical k and k' match at u_i and k'(0)=0 by symmetry. Consequently k(u)-k(0)=O(qu^2). Since the physical squared interference is k(u)^2(1-u^2)/4, it is strictly smaller than at zero imbalance, uniformly for all sufficiently small q and u>0 here. Both value branches at a tie extend locally in the penalty; this follows from F_m''>0 for the asymmetric one and from the restricted symmetric branch for the other. Their derivatives are twice their squared interferences. Each tie therefore changes the winner from symmetric to asymmetric as the penalty increases.

For fixed small q, limits of asymmetric winners at this transition cannot merge continuously with the symmetric one because u>=u_i>0. Compactness of global winners consequently forces a tie at any change of type. The two adjacent uniform intervals in milestone-4-sparse-interior-layer.md have opposite winning types, so at least one tie occurs. There can be at most one because every tie has the same strict crossing orientation. To make the neighborhood argument uniform, choose a small fixed compact L interval about L0: the limiting ratios at its endpoints and throughout it lie in the curvature neighborhood after shrinking the interval, by compactness and continuity of the limiting optimum. Outside this interval the two previously proved uniform regimes apply. Together with the threshold theorem this gives the entire ray.

## Position of the exchange

Write A(q,L) for the coefficient of u^2 in the common reduced loss. At a global tie A>=0 since the symmetric point minimizes. A=0 would give smaller common loss for a small positive u by the negative quartic. Also A=O(q^2). Otherwise at u_i all of F_c(u_i)-F_c(0), F_c'(u_i) and F_c''(u_i) are positive by the even Taylor expansion, the bounded higher coefficients and u_i=O(q). Matching derivatives and F_m'''>0 then keep the mixed loss strictly increasing to the right, contradicting the tie. The same bounds show that a fixed sufficiently large constant times q^2 is an upper bound for A at the tie.

The coefficient of q in A at L=L0 is 141/128. To compute it, first minimize exactly in scale at fixed normalized biases. At q=0 the leading optimal normalized biases divided by q are C0/2 and A0/2, where A0=(1+u)/2 and C0=(1-u)/2. Substituting these in the scale-minimized loss gives the correct first derivative in q of the scaled optimized value by bias stationarity, identically in u. Expand the rational objective to order q^3 before taking its u^2 coefficient. The exact replay in check_sparse_jump_limit.py verifies this coefficient, the negative common quartic, and the positive mixed cubic. Analyticity now gives

    A(q,L)=-(L-L0)/2 + (141/128)q + O(q^2+q|L-L0|).

The tie bound on A first gives L-L0=O(q), then gives L=L0+141q/64+O(q^2). Multiplication by q^2 proves the expansion for T. The disappearance expansion and the eight configurations there are proved in milestone-4-sparse-boundary-layer.md.
