# Both biases are positive at every opposite-sign non-axis global minimum

**Verified analytic proposition.** For every 0<S<1, positive feature importances and positive regularization, any global minimum with opposite nonzero weights has strictly positive biases in both outputs. This conclusion is conditional on the sign for unequal importances. At equal importance the existing sign theorem gives it for every non-axis global winner.

Write F(alpha,beta,bias) for one output loss with physical signal alpha>0 and *negative* interference coefficient -beta, beta>0. At a global winner each bias is stationary and live by the scalar reduction theorem. In particular the other output has strictly positive derivative with respect to its interference magnitude. Differentiate the network objective with respect to the logarithm of the magnitude of the chosen weight. Its own signal changes at rate 2alpha, both interference magnitudes at rate beta, and the penalty derivative is positive. The stationarity equation, dividing by the chosen positive feature importance, therefore requires

    2alpha F_alpha + beta F_beta < 0.

We prove that a live stationary bias <=0 has the opposite strict sign. Normalize the signal by alpha and put x=beta/alpha>0 and y=-bias/alpha. A live nonpositive bias gives 0<=y<1. Let M(a,x,b)=E[(aX-xY+b)_+^2], B=M_a/2, D=M_b and N=2B_b, with the partial derivatives taken before setting a=1,b=-y. D>0, and bias stationarity gives alpha=N/D by homogeneity. Consequently the sign of the required derivative equals the sign of

    R = N(2M_a+x M_x) - 2D(2B_a+x B_x).

There are two chambers. In the first, the signal-plus-interference corner is nonpositive. Direct integration gives

    R = q^2(1-y)^4 [4Sx+q(1-y)] [6Sxy+q(1-y)(1+2y)] / (36x^2).

Every factor is strictly positive. In the second chamber x<=1-y. Set z=x/(1-y). The exact expression becomes

    R = q^2 [qx(3-2x)+6y(1-y-qx)] (1-y)^3
        * [4-q(z^3-4z^2+6z)] / 36.

Here x<=1 and 1-y-qx>=0, so the first bracket is strictly positive. On [0,1] the polynomial z^3-4z^2+6z increases from 0 to 3 (its derivative is at least one). The final bracket is therefore positive. The formulas apply at y=0 and agree at x=1-y. The double atom has target zero, so its squared positive-part contribution causes no first-derivative discrepancy at bias zero. All other crossing sets have zero probability or matching first derivatives. Thus R>0 in all live nonpositive cases, contradicting weight stationarity. Applying the same argument to each output proves the proposition.

Replay check_opposite_global_bias_sign.py for the two polynomial identities. The strict signs follow from the displayed factorizations without an interval cover.
