# Strict common/common exclusion for 0 < S ≤ 1/32

**Verified, 2026-12-22.** For either ordering of the feature labels,
positive importances and positive penalty, no unequal-magnitude global
minimizer in the strict common/common chamber has singular Hessian on
this strip. This includes the upper face. The result permits regular
winners and says nothing about a singular activation interface.

## A feasible fourth-order test

Use the ordered chart of interior-transverse-regularity.md. Set
q=1-S, m=q/2, v=q/3-m², T=1/|w1 w2| and d=|weak|/|strong|. For the two
features use (x,H,σ)=(1/d,h,1) and (d,dk,-1). The physical signal is
x/T, interference is -1/T and bias is (1-H)/T. Let V denote the
normalized candidate loss after division by strong importance.

For one feature define

    r = 1-H+m(x-1-T)
    f = Sq H³/3 + q² H⁴ (1/x + T/x²)/12
    F = v((x-T)²+1) + r² - V_i T² - f.

The original chamber loss minus V_i, multiplied by T², equals F.
The scale and bias equations give

    r = -f_H/2,     V_i = v(1-x/T) - mr/T - f_T/(2T).

Here V_i is an allocation making F_T vanish at the point. Its weighted
sum is V by the scale equation for T²(J-V), since the penalty becomes
constant. V_i stays fixed under differentiation. Also

    T = (qx+1+S-2H+Sq H²+ℓx)/(q-ℓ),   ℓ=q²H³/(3x²).

The denominator is positive since H ≤ x and H<1. Disjoint T intervals
therefore exclude stationarity. The strict signal theorem gives
P=-x F_x=x(2v(T-x)-2mr+f_x)>0. The ratio equation gives relative weak
importance P_strong/P_weak. Dividing each F by its own **fixed** P and
summing scales the objective difference by a common positive factor,
up to a constant after multiplication by T².

At a singular global winner the kernel changes the ratio by transverse
regularity. Normalize the derivative of -log d to one and take

    x(τ)=x exp(στ),      T(τ)=T(1+yτ+τ²/2),
    H(τ)=H+uτ+m(x-T)τ²/2.

This is a feasible curve for small τ in both directions. Let Z=F_HH,
U=F_xH, J=F_TH, X=σx. The transverse rows of the kernel equation fix

    y = -Σ X(F_xT-UJ/Z)/P  /  Σ T(F_TT-J²/Z)/P,
    u = -(UX+JTy)/Z.

The checker requires positive Z, P and radial denominator. The choice
of H'' makes r'' zero. Write t=Ty. The fourth derivative on this curve is

    F'''' = 8vx(2x-T-σt) + 3T(2mr+f_T) + 2mrx
            + 8mX(m(X-t)-u) - f''''.

The final derivative is along the entire curve. check_common_fourth.py
derives the identity from chamber_loss for both signs, verifying that
the difference before imposing scale stationarity is 3T F_T. It rejects
a reversed clipping sign. At a local minimum the first derivative
vanishes, the kernel makes the second vanish and the third must vanish
by two-sided feasibility. Thus Σ F''''/P < 0 contradicts minimality.
The chosen acceleration need not minimize the fourth variation. A zero
upper bound would be insufficient. The proof uses strict negativity.

## Coverage and verification

The frozen transverse certificate partitions the full domain. Its
common chart has 76 relevant depth-20 survivors intersecting 0<S<1/32.
All other low leaves were excluded by stationarity, competitors or a
negative Hessian direction. The surviving leaves have five zero S bits.
Their closed upper faces and the earlier closed internal faces include
S=1/32. All S,d,h,k paths here cycle in the order d,S,h,k.

The discovery run used the implicit bias and Schur test. It left 267
boxes, subsequently covered by 2,226 strict fourth-order bounds and
44 incompatible time intervals. The proof does **not** depend on those
search filters. common_low_independent.py starts again from the 76
roots. It produced a complete 2,972-leaf partition with 480 integer
Bernstein exclusions, 44 disjoint time tests and 2,448 negative fourth
variations. The integer tests are E, negative penalty or either positive
axis gap as in ordinary-interior-comparison.md, allowing rational
multiples of the bias equation E=0.

audit_common_low.py checks the complete prefix partition against the
earlier certificate and replays all 480 integer witnesses. It rebuilds
the other 2,492 leaves at 256-bit Arb precision with extra subdivisions
where needed, obtaining 64 time exclusions and 2,999 strictly negative
fourth variations. It uses multinomial coefficients for H(τ)^n, while
the producer multiplies truncated series. Both preserve y as a polynomial
variable until after adding the features. The proof shares the earlier
low-degree moment and Bernstein routines. Omitted leaves and reversed
signs are rejected. The first replay attempt used the mixed strip's
different coordinate order and failed an integer witness. Only the
corrected audit-common-low-2 run is used.

## Reproduction

From experiments with assertions enabled, call check_common_fourth.check()
and audit_common_low.audit() without overwriting the reports. Frozen
inputs are certificates/interior-transverse-regularity-v1.json and
experiments/output/common-independent-v1.json. In a fresh copy with
output destinations absent, regenerate with the following commands.

    python common_low_independent.py 16000 v1
    python check_common_fourth.py
    python audit_common_low.py

Use solver/run_instrumented.py with a fresh log directory and a five-second
sample interval for each. Successful log folders under experiments/output
are common-independent-2, common-fourth-check-1 and audit-common-low-2.
The reports common-fourth-identities-v1.json and common-low-ordinary-v1.json
are in certificates. Versions are Python 3.13.4, SymPy 1.14.0 and
python-flint 0.9.0.
