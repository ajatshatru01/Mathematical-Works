# Regularization geometry and threshold characterization

Status: ANALYTICALLY_PROVED, 2026-11-28. Fixed S in (0,1), I>0; regularization is positive. Let E(x) denote unregularized reconstruction, R(x)=2w1^2w2^2, A=min(1,I)v and V(lambda)=min_x(E(x)+lambda R(x)). Dependencies: positive-lambda existence, axis optimum and previously proved finite threshold bound.

V is nondecreasing because R>=0. It is concave because the infimum of affine functions of lambda is concave: substituting each configuration into a convex combination of two regularizations and taking the infimum proves the defining inequality. It is finite, hence continuous on (0,infinity).

For ANY global optimizers x1,x2 at lambda1<lambda2, their two optimality inequalities add to

    (lambda2-lambda1)(R(x2)-R(x1))<=0.

Thus interference is nonincreasing across all selections of global minimizers, including at coexistence. The first inequality also gives E(x1)<=E(x2). Once an axis is optimal at lambda0, every non-axis point has strictly larger loss at any lambda>lambda0, because its penalty increases strictly while the axis value stays A. Reappearance is impossible.

Define H(t) by the directive's fixed-interference infimum for t>0 and H(0)=A. Infima may be interchanged directly, yielding V(lambda)=inf_{t>=0}(H(t)+2lambda*t^2). No general fixed-t attainment theorem is assumed. When H(t)<=A, a minimizing sequence has uniformly bounded a,c by the scalar lower bound (allow a sufficiently small fixed positive slack), and optimal biases admit the explicit bounded intervals. Since ac=t^2>0, the weights are also bounded away from zero. Passing to a subsequence proves attainment in this relevant case. Convexity of individual H branches and a complete fixed-t classification remain UNRESOLVED.

For non-axis x let Q(x)=(A-E(x))/R(x). Then

    lambda_c=max(0,sup_x Q(x))
            =max(0,sup_{t>0}(A-H(t))/(2t^2)).

Proof: E(x)+lambda R(x)<A iff lambda<Q(x); taking existence over x proves the characterization. The previously proved upper bound makes this supremum finite from above. At positive lambda_c all configurations have loss>=A, so axes are optimal. Non-axis coexistence occurs exactly when a non-axis point attains Q=lambda_c. If lambda_c=0, only axes minimize for every lambda>0, since Q<=0<R's positive coefficient lambda.

If lambda_c>0 and the quotient supremum is not attained, every sequence of global minimizers at lambda_n increasing to lambda_c has t_n->0. Indeed lambda_n is eventually bounded below by lambda_c/2, so the explicit compact bounds are uniform. Any subsequence with t bounded away from zero has a non-axis limit. Continuity of the objective and V forces it to minimize at lambda_c, contradicting nonattainment. Every limit is therefore an optimal axis. This supplies a precise continuous-disappearance conclusion under nonattainment, without claiming which parameters satisfy that condition. Attainment is the exact coexistence criterion; it does not by itself exclude additional branches approaching the axis at the same threshold.
