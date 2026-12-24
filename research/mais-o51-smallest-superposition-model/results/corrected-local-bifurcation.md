# Corrected local axis expansion

Date: 2026-11-27. Status: `verified` for the local coefficients, admissible minimizing slopes, and positive reduced quartic at the I=1 cubic-zero point. Global phase selection is `unverified`.

**Scope update, 2026-12-05:** `milestone-6-local-tricritical-unfolding.md`
now proves the global disappearance interpretation near (S0,1), using
the subsequently completed equal-importance exhaustion and the unequal
orientation bound. The local calculation below remains unchanged. This
does not promote its cubic-zero curve to a global boundary at all sparsities.

Consider the negative-cross-weight S-I branch near the axis (w1,w2)=(1,0), with a=1+kappa*zeta, c=zeta^2/a, b1=theta*zeta, b2=(1-c+zeta)mu, zeta>0. Work with fixed S in (0,1) and fixed I>0; the favored-axis interpretation uses I<=1. For theta in (0,1), these biases are in the claimed chambers for all sufficiently small zeta.

The exact chamber expansion is

    L-Iv = [C(kappa,theta)-Iv+2lambda] zeta^2
           + c3(kappa,theta,I) zeta^3 + c4(kappa,theta,I) zeta^4 + O(zeta^5).

The remainder here is local at fixed parameters; it is not a uniform sparse-limit claim.

## Corrected slopes (`verified`)

Minimizing C in kappa gives kappa_star(theta)=3(q-2theta)/4. The resulting C_red has

    C_red'(0)=-q^2/4<0,
    C_red'(q/2)=Sq(S+1)^2/4>0,
    C_red''(theta)=[4Sq theta+4(S-1/8)^2+15/16]/2>0 for theta>=0.

Therefore its unique minimizer on theta>=0 lies in (0,q/2). Solving its quadratic first-derivative equation gives

    theta_star=[sqrt(12S^4+4S^3-3S^2+2S+1)-(1-S+4S^2)]/[4S(1-S)].

This verifies the corrected numerator and admissibility for the whole open S interval, not merely at one point. It also gives kappa_star>0. C_kappa,kappa=2q/3>0; together with C_red''>0 this proves the full Hessian of C is positive definite at the minimizing slopes.

## General-I cubic-zero curve (`verified`)

After inserting the minimizing kappa and theta,

    c3(S,I)=2I v kappa_star - q^2(1-theta_star)^4/6.

Hence it vanishes precisely at

    I_cubic(S)=4q(1-theta_star)^4/[3(1+3S)(q-2theta_star)],

and its sign is the sign of I-I_cubic(S). The denominator is strictly positive. This curve is a local coefficient-zero curve, not an established global transition curve. A physical local bifurcation at positive regularization also requires lambda_loc=(Iv-C_true)/2>0.

## Reduced quartic at I=1 (`verified`)

Allow the slopes themselves to vary at next order. With H the Hessian of C and g the slope-gradient of c3, the correctly minimized quartic is

    c4_reduced = c4 - (1/2) g^T H^(-1) g,

evaluated at the leading minimizing slopes. To derive it, write (kappa,theta)=p_star+zeta*d+O(zeta^2). The quartic contribution is c4+g^T d+(1/2)d^T H d, uniquely minimized by d=-H^(-1)g. The positive-definite Hessian also permits a local smooth minimizing branch by the implicit function theorem. This argument concerns the local S-I chamber neighborhood, not all global candidates.

At I=1 the polynomial

    144S^6-360S^5+129S^4-12S^3-26S^2-4S+1

has a unique root in (0,1), approximately 0.133554589769. The exact checks isolate this root between

    240560438280831/1801214310165830
    and 157582438269011/1179910316382159.

Polynomial remainders exhibit an admissible theta satisfying both C_red'=0 and c3=0 at this root; thus it is not a spurious root introduced by elimination. Exact rational interval bounds place theta in (36701991/100000000,18350997/50000000) and certify c4_reduced>0 there. Its approximate value 0.0386025203338294 is explanatory only; the sign proof uses rational arithmetic.

Reproduction: `.venv/Scripts/python.exe research/mais-o51-smallest-superposition-model/experiments/verify_local_coefficients.py`. All symbolic identities, branch checks and interval assertions pass. This repairs a local bifurcation gap; it does not establish that no other phase preempts the branch.
