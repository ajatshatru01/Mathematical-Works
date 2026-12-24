# Global sparse threshold exchange near S=0.76338

## Local phase sequence on the high-sparsity side (verified)

Write Q_s and Q_a for the symmetric and asymmetric analytic axis-tie penalties isolated below. For S just above SB and penalties in a neighborhood of the triple point, increasing the penalty gives successively 2 symmetric winners, 6 winners at a unique exchange T(S), 4 asymmetric winners, 8 winners at Q_a(S), and 4 axes above it.

At the triple point the shape quotient Hessians are nonsingular by the certified gradient contractions. They are negative definite because the shapes attain the global quotient maximum (extend the symmetric chamber through d=1 using the original smooth physical coordinates). After minimizing over scale, the excess above the axis loss is

    (2q/3-v) * 2 d^2 * (lambda-Q) / (A+2 lambda d^2).

Thus each reduced loss Hessian is positive definite at its tie. The optimizing scale has positive second derivative in the loss. Both minimizing branches and their losses continue analytically in S and lambda. The biases are interior. Exhaustion at the triple point and uniform compactness force all nearby winners close to these branches or to axes. The strict small-d bound below persists near the triple point by its strict margin, since W there is a lower bound on the triple-point penalty. This excludes non-axis winners approaching an axis. Local analytic uniqueness exhausts the remaining candidates.

The loss derivative along each stationary branch in lambda is m=2t^2, with t=d(2q/3-v)/B at its own tie. Exact Bernstein bounds in check_sparse_exchange_slopes.py give 0.579<t_s<0.582 and 0.571<t_a<0.573 on the respective root boxes. Hence m_s>m_a>0 at the triple point. The two losses cross transversely in lambda, giving the unique analytic curve T. Just above SB, Q_a>Q_s. At Q_s the asymmetric loss is already below the axes, so T<Q_s. The symmetric loss increases faster through T. This proves the order and counts locally. Just below SB the continued exchange lies above both axis ties, where the axes win.

The asymmetric phase opens linearly. Differentiating the two loss equalities to v(S) on the corresponding tie curves and the equality of the losses on T gives the following identity at SB:

    (Q_a-T)' = m_s (Q_a'-Q_s') / (m_s-m_a) > 0.

Strict positivity uses the certified crossing of the quotient slopes. The argument gives no quantitative neighborhood radius.

**Verified computer-assisted theorem.** At I=1 there is exactly one sparsity SB in the closed strip [0.76338,0.76339] where the two threshold orbits below exchange optimality. At lambda_c the four axes always minimize. Below SB in this strip exactly one opposite-sign symmetric orbit also wins (six configurations in all). Above SB in the strip exactly one asymmetric opposite-sign orbit also wins (eight in all). At SB both non-axis orbits and the axes win, giving ten configurations. For every SB<S<1 all non-axis minimizers at disappearance have unequal weight magnitudes. Uniqueness of the asymmetric orbit outside the certified strip is open.

## Scale quotient and compact cover

Use d,r,f,g and the exact chamber interpolation from milestone-4-global-crossing.md. Orient a>=c, so d is in (0,1]. For live unrelaxed shapes write A,B for the sums of the two normalized moments. Their exact largest axis-comparison quotient over positive scale is

    Q = (B^2/(2q/3-v)-A)/(2d^2).

The unique scale attaining it is r=(2q/3-v)/B. For a symmetric negative trial with H=0.11552 let W(S) be its exact optimal quotient. Any threshold winner must reach at least W. The previous jump theorem guarantees a positive threshold and attainment by at least one non-axis shape in the strip.

For 0.01<=d<=1 the checker compares the determinant G=(C-v)*(A+2W*d^2)-B^2 to zero on the full chamber domain. It centers each fully active output, adjusting C,A,B as in the earlier global crossing proof. Dead outputs and both-active pairs are excluded there too. For the two candidate unrelaxed negative pairs, it can alternatively exclude stationary points by signs of their polynomial gradient equations. With d>0 an unrestricted global non-axis shape maximizing the quotient must be stationary, including at activation interfaces and at d=1 (the physical configuration can vary on both sides). Chamberwise first derivatives agree on the interfaces. The candidate parametrizations are differentiable from inside the chamber, so the corresponding derivatives vanish there as well, even if a coordinate map degenerates exactly at a boundary.

The checker exhausts all such shapes down to one rational outer box for each of two candidate chambers: the symmetric candidate in (++-+,++-+), and the asymmetric candidate in (++-+,++--), strong output first. Every leaf outside those boxes has G>0 or a strictly nonzero candidate gradient component. The two candidate covers have respectively 1,718 and 3,124 leaves. Their finite bounds are specified in check_sparse_exchange.py. For d<=0.01, the scalar bound gives r<25 and c<=0.0025. If r<=0.95, the strong loss is at least v*(0.05)^2 while c<=0.000095. If r>=1.25 the strong loss is at least q/243. Both excesses exceed 2vc. Thus 0.95<r<1.25 and t<=0.0125. A weak output not fully active predicts at most c+2t<0.028; its loss alone would exceed v since mu>0.056. The centered weak output plus penalty then gives excess over v at least (v+2W-2v/0.95)*t^2>0. All numerical margins are exact polynomial tests.

## Stationary branches and exchange

In each outer box the code multiplies the rational gradient by a common nonvanishing factor and a fixed invertible matrix. Write the resulting polynomial vector F. At fixed S, use a moving rational center m(S), linearly interpolated from the two recorded endpoint approximants. Subdivide the outer box using the Bernstein coefficients of F and of the residuals x-m-F. A sign excludes a zero, or strict componentwise bounds on that residual force every zero into |x-m|<rho. The radii are (0.0000005,0.0000002,0.000002). All packed coefficient bounds use outward integer floor and ceiling, including every midpoint. Their common scales are positive, and the starting absolute coefficient bound 2^53 keeps addition inside signed 64-bit range. Splitting choices do not enter the sign test.

On each of 16 sparsity panels, Bernstein bounds prove for every row i

    |F_i(m)| + sum_j rho_j sup |delta_ij - partial_j F_i| < rho_i.

These inequalities give both a strict self-map and a contraction in the weighted maximum norm. The tube lies inside the outer box and the formulas extend smoothly across d=1. Consequently each S has a unique stationary root in each outer box and the branches are analytic by the implicit function theorem. The symmetric first root has d=1: the scalar symmetric shape derivative has opposite signs at H=0.11551 and H=0.11554; interchange symmetry makes its scalar stationary point stationary also in all shape coordinates. It lies in the certified outer box, so uniqueness identifies it. The second branch is strictly interior with d<1. Both candidate orbits have feasible biases and positive scales.

The value derivative along a stationary branch is the partial S derivative of Q. The checker proves this derivative is below -0.0266 on the symmetric root tube and above -0.0266 on the asymmetric root tube. Thus Q_asym-Q_sym is strictly increasing. At the left endpoint, separate tiny contraction boxes put the common rational separator 0.03914611935 strictly below Q_sym and above Q_asym. At the right endpoint the strict order reverses around 0.039145853. This proves the unique crossing, and exhaustiveness of the shape comparison proves global selection. For lambda above either threshold, every non-axis point incurs a strictly larger loss by the increasing penalty.

For 0.76339<=S<=0.79 the extension checker interpolates seven rational feasible (++-+,++--) shapes. On each closed panel it verifies that the quotient of the feasible shape exceeds the quotient of every negative equal-magnitude shape with 0<=H<=1, by a two-variable exact Bernstein test. The symmetric-family theorem covers every competitive equal shape. Since the global threshold is at least the witness quotient, all coexisting non-axis orbits are asymmetric. The sparse witness in milestone-4-dense-and-crossing.md extends that conclusion up to S<1.

## Replay

Run python experiments/check_sparse_exchange.py and python experiments/check_sparse_exchange_extension.py. The exact endpoint inequalities include a sign reversal, so imposing one branch as the winner throughout the strip fails at the opposite endpoint. Floating-point centers are stored as rational approximants and are verified by strict contractions. Endpoints of the isolating sparsity strip are exact decimals. Claims outside this strip use only the separate strict witness comparisons. This theorem by itself does not exclude an additional exchange to its left.
## Exhaustion of the intervening threshold strip

**Verified.** For every Sx<=S<SB, the only non-axis threshold configurations are the two symmetric ones. At SB exactly these and one asymmetric orbit coexist with the axes. For every SB<S<1 every non-axis threshold configuration is asymmetric. In particular SB is the unique change from symmetric threshold coexistence to purely asymmetric threshold coexistence above Sx.

Here is the missing comparison on [0.5017,0.76338]. On nine closed rational panels use negative equal-magnitude witnesses with H interpolated between the values recorded in check_symmetric_threshold_band.py. Each lies strictly between zero and one; maximizing over scale gives a positive feasible quotient W (positivity follows also from the strict small-ratio tests or direct moment evaluation). At any candidate attaining the true threshold, the axis-comparison quotient is at least W. For 0.01<=d<=1 all live chamber pairs other than negative (++-+,++-+) are strictly excluded by the standard centered determinant G at W; the replay includes both signs and all finite chamber parameters. For d<=0.01 the uniform scalar bounds give r<25, c<=0.0025, 3/4<r<5/4 and t<=1/80. The weak output is fully active, and the strong bias slope lies between -8 and 5 by the same elementary bounds as in milestone-4-intermediate-disappearance.md, with all margins rechecked. In each of the six normalized chambers the small-ratio checker proves the regular determinant after division by d^2 strictly positive at W, including both sign interfaces. The polynomial is rescaled by the positive factor 2q/3-v.

In the remaining chamber both biases/t are f and 1-d+d*g. The exact quotient has the form N/(96*(7-3S)*d^2). At an unrestricted stationary shape both N_f and N_g vanish, as does d*N_d-2*N. To resolve the whole line of symmetric stationary shapes consider

    F1=d*N_d-2*N-(g-1)*N_g,    F2=N_f-N_g.

Each vanishes identically at d=1,f=g (the checker verifies this by exact polynomial division). For each Fi form C_i1=(Fi-Fi(1,f,g))/(d-1), C_i2=Fi(1,f,g)/(f-g). This gives the exact identity F=C*(d-1,f-g)^T everywhere. If det C is nonzero, stationarity forces symmetry. The checker either excludes a shape by a strict value gap below W, proves a strictly nonzero bias derivative, or proves a strict sign of det C. It covers the whole closed oriented box for each panel. A competitive symmetric point belongs to the unique orbit of milestone-4-symmetric-family.md. The compactness and threshold-attainment proof applies on this strip, so that orbit must win, and lambda_c=M there. The previously certified adjacent intervals meet at their endpoints. Replay this comparison with python experiments/check_symmetric_threshold_band.py.
