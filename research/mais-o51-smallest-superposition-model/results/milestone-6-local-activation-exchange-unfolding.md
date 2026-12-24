# Local unfolding where exchange meets activation

**Verified local consequence of the exact seed certificate and cited
equal-importance theorem; final independent audit pending.** This is
a local theorem with an unquantified neighborhood, not a global
classification of the normalized domain. The defining seed is the established
equal-importance point Sstar in (0.34410,0.34414) from
`milestone-4-low-ray-exchange.md`.

## Local theorem

There is a neighborhood of (Sstar,1) and a curve S=C(I), with C(1)=Sstar,
where the internal global exchange meets the weak-output activation
interface. Write A(S,I) for the penalty of the continued low-ratio branch's
activation and T(S,I) for the local global exchange. For I<1 sufficiently
close to one, both retained branches have feature 1 stronger.

For S<C(I), T<A: the high-ratio common-chamber orbit gives way to a distinct
low-ratio common-chamber orbit, whose weak output subsequently becomes fully
active. For S>C(I), A<T: the activation is not globally competitive; the
low-ratio orbit enters the minimum already with a fully active weak output.
At S=C(I), T=A and the low-ratio co-winner is exactly at activation.
Counts at the exchange are 2/4/2; an activation of a sole winning orbit
preserves the count two. At the equal-importance endpoint the corresponding
exchange count is six, because the low-ratio orbit has both feature
orientations. No continuous family occurs in this neighborhood.

## Exact seed and continuation

Use (d,f,h,S,lambda) as the five seed variables. The equations are

    E=0, W=0, G=0,
    B0_h*(2*N*A0+V)-N*B0*A0_h=0,
    2*N*lambda-V=0.

Here E,W,N,D,V and G are the polynomials in
`experiments/check_low_activation_exchange.py`; G is a positive multiple
of the low-ratio interface value minus the optimized symmetric value.
The scale on the low branch is N/D. The fourth equation imposes symmetric
bias stationarity. Root selection requires the isolating rational cube,
the established Sstar bracket, the physical root brackets recorded by that
checker, and positive scale and penalty. A numerical root alone is not
accepted. The checker `check_unequal_activation_exchange_seed.py`
proves a rational contraction and rejects a displaced false root. The
certificate is `certificates/unequal-activation-exchange-seed-v1.json`.
Its seed has S approximately 0.3441188869672501 and penalty approximately
0.0051551960137411115; these decimals are descriptive, not root selection.

The certificate also proves full positive-definite reduced shape
Hessians at both shapes (1,h,h) and (d,f,1), a strict axis gap, strict
interference ordering t_high>t_low, and the oriented derivative of G
along E=W=0. Positive optimized-scale curvature then restores full
nondegeneracy. The equal-importance low-ray theorem already establishes
that these are all global orbits at the seed, including feature swaps.

The physical objective is C2 across this weak activation interface: the
crossing corner has zero point mass, and the chamber formulas agree
through second derivatives. Therefore the stationary gradient is C1;
positive Hessians give unique C1 local branches, analytic on each side.
The established low-ray continuation has g decreasing with d and lambda
strictly decreasing with d at the interface, so g_lambda>0. This supplies
the nonzero derivative needed to continue g=1 as A(S,I). The interface
equations themselves are polynomial, giving an analytic interface locus.
No claim of analyticity across the chamber change is needed for T.

## Global exclusion and original feature labels

Uniform coercive bounds near the positive seed penalty restrict competitive
configurations to a compact set. A sequence of additional global minimizers
at parameters tending to the seed would limit to a seed minimizer. Disjoint
neighborhoods of those minimizers, together with local stationary uniqueness,
therefore exhaust all nearby global possibilities. The strict axis gap
persists. This is a local compactness argument, not a uniform global
parameter-rectangle certificate.

The certified seed sign D/4-N*d^2>0 makes the weaker squared signal less
than one quarter. After swapping the low-ratio orbit, the more important
signal would be less than one quarter. The global orientation bound in
`milestone-6-orientation-bound.md` requires it to exceed 1-1/sqrt(2),
so that orientation is impossible for nearby I<1. The retained low-ratio
orbit consequently has feature 1 stronger.

For the high-ratio branch, use the antisymmetric coordinates and response
argument of `milestone-6-local-exchange-unfolding.md`. At the seed the
single-output signal derivative has sign rho*M_a-M_aa, with rho=B/T
on the symmetric shape. The certified exact sign T*M_aa-B*M_a>0, together
with the positive antisymmetric Hessian block, gives z_I<0. Since z=0
at I=1, I<1 gives z>0: feature 1 is again stronger.

## Ordering and root selection

Let H be the difference of high- and low-ratio branch values. The envelope
identity gives H_lambda=2*(t_high^2-t_low^2)>0. Thus H=0 defines a unique
local C1 exchange surface T(S,I), analytic within each chamber sector.
All nearby global winners are its two branches, so the sign of H gives
the stated counts and comparison. The roots are isolated by positive
Hessians; no continuous family survives.

At the activation, let F(S,I)=V_low(S,I,A)-V_high(S,I,A).
The established oriented derivative of G yields F_S>0 at the seed.
The implicit function theorem gives a unique C1 meeting curve S=C(I)
and sign(F)=sign(S-C(I)). Since H(A)=-F and H is increasing, F<0 gives
T<A, whereas F>0 gives A<T. At equality both events coincide. Strict
interference ordering also prevents a second exchange in this neighborhood.
The neighborhood lies below disappearance because the axis gap is strict.

The prescription within the local neighborhood is:
select the unique continued physical roots in their local neighborhoods,
compare their exact values K-B^2/T, and restore simultaneous weight-sign
symmetry. The common root recovers rho=B/T, weights
(sqrt(rho),-d*sqrt(rho)) and biases
(rho*d*f,rho*d*(1-d+d*g)). On the affine part the weak bias is
mu*(1-rho*d^2+rho*d). The strong bias remains rho*d*f.

Remaining limitations: no rational neighborhood size is asserted; no
remote exchange or phase is excluded outside the local neighborhood;
the other normalized-domain joins still require separate proofs.

Replay with the repository Python and `-X int_max_str_digits=0`:
`experiments/check_unequal_activation_exchange_seed.py --input
certificates/unequal-activation-exchange-seed-v1.json --report <fresh-path>`.
The source correspondence uses the equal theorem's identities E=W=0 for
interface stationarity, lambda=V/(2N), its positive scaling of G, and its
matching derivatives at g=1. The seed brackets lie strictly inside the
previously proved Sstar localization, so the contraction selects that same
meeting point, rather than an unrelated algebraic root.
