# Equal-importance phase counts for the dense band

**Verified, computer-assisted.** Fix (0<S<=1/4), equal feature importances, and positive regularization. Below disappearance there is exactly one asymmetric orbit (four configurations). At disappearance there are eight configurations for (S<S_0) and four axes for (S>=S_0). Above disappearance only the four axes minimize. Here (S_0) is the polynomial root specified in milestone-4-intermediate-disappearance.md. Counts identify both weights and optimal biases.

## Chamber reduction

Order the absolute weights and put d=|w_small/w_large|, r=w_large^2, t=rd and q=1-S. Positive interference is excluded by milestone-4-sign-exclusion.md. The dense equal-magnitude exclusion gives 0<d<1. Dead outputs cost at least q/3>v. If the strong output is fully active at its centered bias, so is the weak output at its centered bias since its signal is smaller. The opposite-sign bias is unique. With both outputs fully active the centered reconstruction loss is v times the squared Frobenius distance between the rank-one weight matrix and the identity, hence at least v even before the positive penalty.

For the remaining chambers use the moment, scale, loss and stationarity tests in milestone-4-central-rays.md, omitting its central-band lower bound on t. The scalar bound gives r<25 since (24/26)^2>1-3q/4 here (also for S<=0.5017). A negative stationary bias requires physical signal greater than one. The fixed-bias signal derivative must be strictly negative in each coordinate. In a finite chamber with normalized moment M and B=M_a/2 this requires rB<B_a. The first replay uses these tests. For the negative strong-bias chamber adjoining zero with a fully active weak output it orders d and the distance 1-f from the chart endpoint. The larger distance is the scale and the smaller is its product with a variable in [0,1]. Common positive monomial factors can then be divided out. The point where both distances vanish is an axis.

In the remaining strong chamber (++-+), the second replay excludes each of the two finite weak chambers. It compares with the explicit feasible asymmetric trial of check_dense_all_regularizations.py at the candidate's own regularization. Its other weak-bias test is b_weak >= (q/2)(1-rd^2) when rd^2<=1, by scalar stationarity. When rd^2>1 this inequality holds throughout the two nonnegative weak charts. In the common (++-+) chamber the exact determinant test from the central-ray proof applies since d<1. The two finite weak cases close in 1 and 22 Bernstein leaves. Thus every winner has a finite strong chamber (++-+) and a fully active weak output.

## One curve contains all possible non-axis winners

Let f=b_strong/t. Use the centered affine weak output and write the objective as C-2rB+r^2(A+2 lambda d^2), where C=q/3+v. Use D=M_b and N=M_ab for the strong moment, differentiated in the normalized bias before substitution. Bias stationarity gives r=N/D. Define U=BD-NA. Scale stationarity gives lambda=U/(2Nd^2). The shape equation is d(NA_d-2DB_d)+2U=0. Removing its nonzero factors on this chamber gives the polynomial E in check_dense_stationary_shape.py.

The exact shape replay excludes d>=11/20 in 60 leaves, using axis and explicit trial comparisons and the feasibility of the centered weak intercept. On 0<=d<=11/20, E(d,0,S)<0 and E(d,1,S)>0, and E_f>0 wherever E=0. Thus there is precisely one root f(d) by the intermediate value theorem and the orientation of all simple roots. The implicit function theorem makes it analytic. Write L(d)=U/(2Nd^2) on this curve. For the derivative calculation the exact polynomial V=(U-qdE/72)/d^2 removes the apparent singularity, so L=V/(2N) on the curve for d>0.

The fold replay uses Bernstein enclosures and outward-rounded Arb intervals. It checks t'(d)>0 and, wherever L'(d)=0, L''(d)<0. Specifically f'=-E_d/E_f and f''=-(E_dd+2E_df f'+E_ff f'^2)/E_f. For a dot denoting total derivative, the sign of L' is the sign of V_dot-(V/N)N_dot. At a zero of that expression the sign of L'' is the sign of V_ddot-(V/N)N_ddot. The closed-domain check takes 5,443 leaves. Every stationary point of L is therefore a strict maximum. There can be at most one such point, since between two strict maxima an interior minimum would be necessary.

## Global selection and multiplicity

Fix the actual penalty lambda. Along the stationary curve use the strong rectified prediction and the centered *affine* weak prediction to define a comparison objective H_lambda(d). At a physical winner it agrees with the true objective. Elsewhere rectifying the weak prediction only decreases squared error since targets are nonnegative. A physical global winner must therefore minimize this comparison locally even at the weak activation interface.

At each d all first derivatives of the comparison objective in the scale, shape and strong bias vanish for the penalty L(d). The only change when evaluated instead at lambda is the penalty coefficient. Consequently

    H_lambda'(d) = 4 t(d) t'(d) [lambda - L(d)].

At a stationary root on an increasing segment of L, H_lambda has a strict maximum. At a fold maximum of L, H_lambda increases on both sides. Neither can be a winner. All global winners thus lie on the single strictly decreasing segment of L, where a prescribed lambda has at most one root. Existence below disappearance supplies that root, and the earlier disappearance theorem supplies existence of a non-axis root at equality exactly for S<S0 within this band. Its ordered magnitudes and two biases are fixed. The feature swap and common sign reversal generate four distinct configurations. Axis exclusivity above disappearance and the four axis configurations complete the count.

## Reproduction

Run the following scripts from this problem's experiments directory with the project Python environment. Each constructs its polynomial tests from the chamber moments.

    python probe_low_chambers.py
    python probe_dense_finite_bias.py
    python check_dense_stationary_shape.py
    python check_dense_stationary_folds.py
