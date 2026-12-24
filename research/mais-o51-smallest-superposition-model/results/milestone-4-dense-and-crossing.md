# Equal importance: dense symmetry breaking and a restricted crossing

Status: verified analytic and rational computational results, conditional only on the previously proved dependencies named below. Throughout, 0<S<1, I=1, q=1-S, mu=q/2, v=q/3-mu^2, t=|w1 w2| and the regularizer is 2 lambda t^2.

## Both signs at the axis

From milestone-4-explicit-coexistence-band.md, every competitive sequence of global minimizers approaching an axis at fixed S and positive limiting regularization has bounded normalized slopes. The completed-square limiting reconstruction coefficient, minimized over the signal slope k, is

    D_e(h) = q [v+(h+e mu)^2/4] + S E[(h+eY)_+^2] - v.

The formula follows by conditioning on X=0 and X>0. Conversely each finite slope pair gives a feasible path attaining its coefficient, using the fully active optimal second bias near the axis.

For positive interference write h=-mu-z. The penalty in the atom term becomes E[(Y-mu-z)_+^2]. The strictly convex objective has its unique minimizing z in (0,1-mu): its derivative at zero is negative and at the right endpoint positive, by differentiation of the squared positive part. Compare negative interference at h=mu-z. The squared term is identical and the atom term becomes E[(mu-Y-z)_+^2]. For 0<=z<=mu, put x=mu-z. The positive-sign atom expectation minus the negative-sign one is

    q*((x+S)^3-x^3)/3 - S*x^2 = S^2*(x*(q-x)+q*S/3) > 0.

For mu<=z<1-mu only the positive-sign tail contributes and it is strictly positive. Thus positive interference has a strictly worse optimized quadratic coefficient for every admissible S. The negative-sign coefficient is strictly convex in h. Its minimizing h lies in (0,mu), by the endpoint derivative signs in corrected-local-bifurcation.md. At h=mu the value of D is -S*q*(1-mu)^3/3<0. Consequently the unrestricted optimized local threshold u=-min D/2 is strictly positive. Every lambda<u admits a strict sub-axis path.

## Dense threshold coexistence

Let S0 be the unique root in (0,1) of

    144 S^6 - 360 S^5 + 129 S^4 - 12 S^3 - 26 S^2 - 4 S + 1.

For every 0<S<S0 (S0 approximately 0.13355459), lambda_c>u. At lambda_c the four optimal axes coexist with asymmetric non-axis global minimizers, in at least one orbit of size four. At fixed S the interference of global minimizers from below stays bounded away from zero.

Indeed on the minimizing negative-sign slopes the cubic coefficient is
C=2v*3(q-2h)/4-q^2(1-h)^4/6. Its continuous limit at S=0 is -1/96 since the limiting unique optimal h is 1/2. The resultant of D'_-(h) and C on the interior chamber is (S-1)^4(S+1)^2(3S+1)^2 times the displayed polynomial divided by 9216. The stored local-coefficient proof verifies that the isolated root is on the admissible branch. Thus C<0 throughout (0,S0). At lambda=u the optimized slope path has J-v=C t^3+O(t^4)<0 for sufficiently small positive t. Fixing one such t gives a strict sub-axis witness also at some lambda>u. No competitive sequence with t tending to zero can reach lambda_c>u, since its limiting coefficient plus 2 lambda_c is strictly positive for both signs. Existence, compactness and continuity now yield coexistence as in the earlier band proof. Asymmetry follows from the next result. The cubic argument does not determine disappearance at S=S0.

## Excluding equal magnitudes on an entire strip

For 0<S<=1/4 every non-axis global minimizer has unequal weight magnitudes, for every lambda>0. To prove this take an explicit asymmetric comparison with

    a=7/8, t=0.344+0.30 S, c=t^2/a, z=-t,
    b1=0.2325-0.14 S, b2=mu*(1-c+t).

Decimals denote exact rationals. The checker verifies the first chamber is ++-+ and the second fully active. Denote its reconstruction by E_w and put p=(v-E_w)/(2t^2)>0.

For equal magnitudes write the common squared weight as r and the common bias as rH. For fixed r and sign e the two scalar bias problems are identical, so the infimum over two independent biases equals the infimum over a common bias. Put A=E[(X+eY+H)_+^2], B=E[X(X+eY+H)_+]. The equal-bias reconstruction is 2q/3-4rB+2r^2 A. In a live chamber A,B are positive. Minimizing reconstruction over r gives 2q/3-2B^2/A. Maximizing the axis-comparison quotient over r gives

    T_e(H)=2 B^2/(2q/3-v)-A,

by completing a square in 1/r. At every live shape the checker proves (2q/3-E_w)A-2B^2>0 and p-T_e(H)>0. Closed interfaces use consistency. In the dead region the reconstruction alone is 2q/3>v. At lambda=0 the witness therefore beats every equal-magnitude competitor. At lambda=p the witness ties the axes and strictly beats every such competitor. For each fixed competitor the loss difference is affine in lambda, proving strict exclusion throughout [0,p]. Above p the axes dominate by monotonicity of the positive penalty. At every lambda below disappearance at least four asymmetric weight configurations therefore win, counting feature swap and simultaneous sign reversal; orbit uniqueness remains open.

The checker splits the H line at all corner zeros, removes powers of the distance to the dead endpoint only on the live side, and rationally maps unbounded intervals to [0,1). Rational Bernstein bounds certify the signs. On a cell touching S=0, nonnegative coefficients and strictly positive coefficients on the upper S face ensure strict positivity for S>0 including closed H endpoints. The dead endpoint is checked in its own case. A separate checker also excludes equal magnitudes at u throughout 0<S<=0.134 using the explicit h=mu comparison alone.

## Restricted crossing near one half

For 1/2<=S<=0.5017 the maximum of T over both signs and all H has a unique maximizing sign and shape (negative sign, 0.28<H<0.30). Write M(S) for this restricted threshold. Its unique crossing with u(S) occurs at a sparsity Sx satisfying

    10520508391/20971520000 < Sx < 21041016799/41943040000.

Every other shape outside the stated chamber box loses to the rational test shape H=0.29 by a strict polynomial comparison. Inside, T is strictly concave with opposite derivative signs at the two endpoints. The maximizer for u lies in 0.078<h<0.083 by the same checks on -D/2. The checker proves partial_S T>0.07 and partial_S(-D/2)<0.07 on their respective boxes. Stationarity and strict curvature imply M-u is strictly increasing. At each bisection point rational tangents to the two concave curves enclose their maxima; the opposite signs at the final endpoints give the bracket. The displayed equations and isolation specify an algebraic number, because the rational stationary and value equations over the rationals have a unique admissible crossing in that box.

**Global implication.** For Sx<S<=0.5017, M>u gives a feasible positive-interference-magnitude witness at regularization above u, hence lambda_c>u and threshold coexistence by compactness. At Sx we have lambda_c>=M=u. In the strict case the same argument applies. In the equality case the optimizing symmetric witness attains v at lambda_c itself, giving coexistence directly. Any non-axis tie at threshold bounds the interference of every global minimizer below threshold from below by that of the tied point, by the monotonicity lemma in regularization-geometry.md. Together with the explicit band theorem this proves jump disappearance for every Sx<=S<1. At least one actual change of disappearance behavior lies in (1/2,Sx], since axis-only disappearance persists near one half. The additional asymmetric exclusion is now proved in milestone-4-global-crossing.md, identifying Sx as the global boundary on the strip.

## Replay and open global comparisons

Run these scripts from the problem folder with Python 3.13.4 and SymPy 1.14.0:

    python experiments/check_dense_coexistence.py
    python experiments/check_dense_equal_magnitude_exclusion.py
    python experiments/check_dense_all_regularizations.py
    python experiments/check_equal_importance_restricted_crossing.py

The certified half slice and other fixed-parameter global covers do not furnish uniform inequalities over the missing S intervals. Remaining obligations include comparing unequal-magnitude branches of both signs and their interfaces, proving their multiplicities and exchanges below disappearance, and proving the actual boundary behavior through the intermediate sparsities and high-sparsity asymmetric regime. Hence Milestone 4 remains open.

## Asymmetry at sparse disappearance

**Verified.** For 0.79<=S<1 every non-axis global minimizer at disappearance has unequal weight magnitudes. At least four asymmetric configurations therefore coexist with the four axes. This also excludes symmetric global minimizers for regularizations sufficiently close below disappearance, for each fixed S in this interval. Together with the verified symmetric-only non-axis orbit at threshold near S=3/5, this places at least one further change of threshold orbit type between 3/5 and 0.79 (inclusive of the upper bound).

For the comparison fix d=3/4, a=1/(1+d^2), c=1-a, t=d*a, opposite interference, strong bias q*c/2, weak bias q*a/2. Allow a common positive scaling of both squared weights, the interference and both biases. Throughout the stated range the chambers are ++-+ and ++--, since the strong last corner is positive and c+q*a/2<t. If A is the sum of normalized second moments and B the sum of cross moments, the largest threshold quotient along this ray is

    W = (B^2/(2q/3-v)-A)/(2t^2).

It is attained at finite positive scale because B>0. Hence lambda_c>=W. For every symmetric shape and either sign the checker proves W>T_e(H). This includes unbounded H and configurations with independently chosen biases by the identical scalar problems argument above. The checker substitutes q=1-S before exact polynomial comparisons, splitting the positive finite H interval at 2q and removing only positive powers of q on q>0. The same fixed shape fails the comparison at S=0.77 against an explicitly evaluated rational symmetric bias, which the negative control checks. Earlier threshold coexistence gives existence of a non-axis orbit. Compactness and the positive lower bound on optimal interference from below then exclude accumulation of equal-magnitude winners just below the threshold, since their limit would be non-axis and equal-magnitude at equality. Replay with python experiments/check_sparse_asymmetry.py.
