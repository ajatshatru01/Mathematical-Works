# General controls at participation and equal importance

**Verified analytic consequences of established global bounds.** These
statements hold throughout 0<S<1. They constrain joins of the unequal
phases but do not by themselves classify all interior phase regions.
Write C(S,I) for disappearance, v=(1-S)/3-(1-S)^2/4, and Istar=I_*(S).

## Uniform importance modulus for disappearance

For 0<I1<I2<1,

    0 <= C(S,I2)-C(S,I1)
      <= v*(I2-I1)/(1-sqrt(I2/(1+I2)))
      <= (2+sqrt(2))*v*(I2-I1).

The last bound extends to I2=1 by continuity from below. Thus the threshold
cannot have an unbounded importance slope anywhere in the normalized domain,
including at participation. In particular,

    C(S,I) <= (2+sqrt(2))*v*(I-Istar)   for I>=Istar.

Proof. If C(S,I2)=0 the assertion follows from monotonicity. Otherwise take
0<lambda<C(S,I2) and a global winner there. It is non-axis and strictly
beats the axes. Its unweighted feature losses R1,R2 satisfy R2<v. Define

    Qj = [Ij*(v-R2)-R1]/(2*t^2),  t=|w1*w2|>0.

The threshold quotient theorem gives Q1<=C(S,I1), whereas strict axis
improvement gives lambda<Q2. The scalar bound implies v-R2<=2*v*c for
every c=w2^2: for c<=1 use v-R2<=v*(2c-c^2), and for c>=1 use R2>=0.
Consequently

    lambda-C(S,I1) < (I2-I1)*(v-R2)/(2*t^2)
                   <= (I2-I1)*v/a,

where a=w1^2 and t^2=a*c. The global orientation bound proves
a>1-sqrt(I2/(1+I2)). Taking lambda upwards to C(S,I2) gives the result.
The identity 1/(1-1/sqrt(2))=2+sqrt(2) gives the uniform constant. At
participation C(S,Istar)=0, so substitution gives the stated modulus.

For completeness, the extension to I2=1 uses continuity there: as I tends
up to one, monotonicity gives a threshold limit at most C(S,1). Any fixed
positive-penalty strict axis-beating witness at I=1 remains strict for
nearby I<1; hence the limit is at least every lambda<C(S,1).

## Strict ordering and a join bound from equal importance

Convexity in importance and the zero interval (0,Istar] give, for
Istar<I<1,

    0<C(S,I) <= [(I-Istar)/(1-Istar)]*C(S,1) < C(S,1).

Furthermore C is strictly increasing on (Istar,1]. For Istar<I1<I2<=1,
convexity on [Istar,I2] yields
C(S,I1)<C(S,I2) because the former is positive and its convex prefactor
is less than one. Thus a participating unequal ray cannot have the same
threshold as the equal-importance ray at the same S. At fixed
lambda=C(S,1), every I<1 therefore has exactly the two first-feature axes.
This is compatible with additional non-axis co-winners at the boundary I=1.

If a finite zero-quotient configuration realizes participation at Istar,
write its interference t0>0 and weak loss R20<v. The same fixed trial gives
the additional lower bound

    C(S,I) >= (I-Istar)*(v-R20)/(2*t0^2),  I>Istar.

Together with the upper modulus, this proves linear, nonzero opening of
the threshold near any such finite participation co-winner. This conditional
statement does not assert finite attainment at every sparsity.

## Exact first-order selection at the equal-importance boundary

Fix 0<S<1 and lambda>0. Let M be the complete equal-importance minimizing
set and m its objective value. For any sequence I=1-epsilon upwards to
one and any associated global winners, every limiting configuration belongs
to

    argmax { R2(w,b) : (w,b) in M }.

In particular the equal-importance boundary does not require considering
limits outside its already classified winning configurations. This is a
necessary selection rule; ties in the displayed maximum may require
higher-order comparison and are not declared resolved here.

Proof. Write J_I=J_1-epsilon*R2. If x_epsilon is optimal and y belongs
to M, comparison gives

    0 <= J_1(x_epsilon)-m
       <= epsilon*(R2(x_epsilon)-R2(y)).

Uniform competitive compactness near positive lambda gives convergent
subsequences. Continuity and the same comparison show their limits belong
to M. Taking the limit in the inequality yields R2(x0)>=R2(y) for every
y in M. This also proves the exact directional value expansion

    min J_(1-epsilon) = m - epsilon*max_M R2 + o(epsilon).

The expansion follows by using a maximizer in M as a trial for the upper
bound and compactness of optimal sequences for the lower bound. The biases
are included in M; no smoothness, simplicity, or isolated-root assumption
is needed for this limiting statement.

When the maximizing equal-importance sign orbit is unique and has a positive
definite physical Hessian in a smooth chamber, the implicit function theorem
and compactness strengthen this to unique continuation for all sufficiently
small epsilon>0. At a weak activation interface use the established C2
matching and the C1 gradient version instead. At an equal-value tie between
two nondegenerate continued branches with distinct interference, the local
exchange surface obeys

    partial_I T = -(R2_A-R2_B)/(2*(t_A^2-t_B^2)).

This is the implicit derivative of the exact branch-value equality. It
requires a nonzero denominator; it supplies no conclusion at a merged or
tangent branch. Exact root comparisons still decide the numerator's sign.

Dependencies: `milestone-5-unequal-participation.md` for the quotient,
convexity, cutoff and sign/bias results; `milestone-5-finite-threshold.md`
for competitive compactness and boundary attainment conventions;
`milestone-6-orientation-bound.md` for the global signal lower bound.
All divisions above have explicitly positive denominators.
