# Unequal unfolding of the exchange born at zero penalty

**Verified local theorem, with exact seed and two Hessian calculations;
final independent audit pending.** The
argument below also depends on the explicit global zero-penalty exhaustion
audit in `milestone-6-zero-penalty-boundary-audit.md`. It describes a local
neighborhood of (S2,1,0), not the full unequal parameter domain.

## Local classification and exact branch selection

Let Vh and Va be the analytic stationary values continuing the symmetric
and first-feature-strong asymmetric zero-penalty winners respectively.
There is a unique analytic equality surface lambda=T(S,I) locally, with
T(S2,1)=0, T_S>0 and T_I>0. Its zero slice is a unique analytic curve
S=Z(I), with Z(1)=S2 and Z'(1)<0. For I<1 in this neighborhood:

* S<Z(I): the asymmetric continuation alone wins at every sufficiently
  small nonnegative penalty; there is no local positive-penalty exchange.
* S>Z(I): the high-interference continuation wins for 0<=lambda<T;
  both orbits tie at T; the low-interference continuation wins for
  lambda>T within the neighborhood. Counts are 2,4,2.
* S=Z(I): the two orbits tie at lambda=0, with four configurations;
  the low-interference orbit alone wins at sufficiently small positive
  penalties. The equal-importance endpoint has six configurations.

Both unequal winners have feature 1 stronger and chambers (++-+,++-+).
There is no local activation change, axis coexistence or continuous
minimizing family. Select the roots by common-chart stationarity near
the two seed shapes and equality K-B^2/Tden between them, with positive
scale, 0<d,f,g<1, and ordered interference th>ta. Here Tden denotes the
quadratic scale coefficient, not the exchange penalty T(S,I).
Recover rho=B/Tden and weights (sqrt(rho),-d*sqrt(rho)), biases
(rho*d*f,rho*d*(1-d+d*g)); include simultaneous weight reversal.
The lower of the two exact values is the minimum, with both selected at
equality. Axis values are strictly higher in this neighborhood.

## Proof obligations and derivation

The seed equations consist of three common-chart stationary equations
for the low-interference root, symmetric bias stationarity, and equality
of their scale-optimized values at lambda=0,I=1. The five unknowns are
(d,f,g,h,S), with the high root represented by (1,h,h). The completed
certificate isolates the root near (.56357,.41852,.822,.5854,.2936),
with S in (.29359,.29361), and verifies strict interference ordering,
the strict axis gap and positive full reduced Hessians of both roots.

The zero-penalty audit supplies the complete seed global minimizer set.
Positive Hessians and scale curvature give unique analytic continuations;
uniform compactness excludes all remote competitors. The two asymmetric
feature orientations split strictly in favor of feature 1 stronger:
the certificate's R2a-R1a>0 gives the first-order split, whose sign
persists uniformly after factoring 1-I. At the symmetric root, eliminate
the biases and use a=t exp(z), c=t exp(-z). Symmetry decouples z from
the symmetric coordinates to first order. The reduced z curvature is
positive. Also partial_z R2=-t F_alpha>0, because weight stationarity
and the strictly positive other-output noise derivative force F_alpha<0,
even at lambda=0. Therefore z_I<0 and I<1 selects z>0, giving a>c.

Write D=Vh-Va. At the seed, envelope differentiation gives

    D_lambda=2(th^2-ta^2)>0,
    D_S=partial_S Vh-partial_S Va<0,
    D_I=R2h-R2a<0.

The last sign follows from equal total losses, R2h=Vh/2 and
R2a>Va/2. The middle sign is an exact seed condition, also consistent
with the prior low-zero-exchange derivative certificate. The implicit
function theorem gives T_S=-D_S/D_lambda>0 and
T_I=-D_I/D_lambda>0, hence Z'(1)=-T_I/T_S<0. Strict D_lambda orders
the values on either side and excludes additional local exchanges.
All four sign inequalities persist in a sufficiently small neighborhood.
The interior chamber margins exclude activation changes there.

## Evidence and remaining scope

The seed witness is `certificates/unequal-zero-exchange-seed-v1.json`,
checked by `experiments/check_unequal_zero_exchange_seed.py`. It isolates
S2 near .2935963073267824 and rejects a displaced false exchange root.
The second certificate `unequal-zero-exchange-seed-fast-v1.json` has
identical rational root inputs, equations, contraction and non-Hessian
sign bounds, and independently proves both Hessian signs using the
stationary identity below. Both sets of source hashes match. A fresh
stored-input replay is additionally run with the fast checker.
The neighborhood is existential and the reused global covers require
the final independent audit. Neither this local result nor the S1 join
establishes exhaustive normalized-domain coverage.

For F=K-B^2/Tden, with K independent of shape, set
Ei=2*B_i*Tden-B*Tden_i. At a stationary root Ei=0 and

    (2*Tden^3/B) F_ij = -4*B_ij*Tden^2
                         +2*B*Tden_ij*Tden-B*Tden_i*Tden_j.

The positive factor preserves definiteness. The difference between
twice the original polynomial Hessian numerator and B times the
displayed matrix is exactly
-Ei*Ej+B*(Tden_j*Ei+Tden_i*Ej), hence vanishes at the root.
The fast checker verifies this identity and rejects its reversed sign.
It encloses the low-degree derivatives separately by rational intervals,
then performs rational interval products and congruence bounds. A floating
Cholesky factor proposes a rational basis only; all acceptance bounds and
the basis invertibility are exact. This establishes definiteness at the
isolated stationary roots, which suffices for local continuation; it is
not asserted to bound the original Hessian everywhere in the root box.

Feature-swap duality gives the I>1 exchange penalty I*T(S,1/I),
the zero curve S=Z(1/I), and the same counts with original feature
labels swapped. Multiply the exact selected loss by I. At I=1 the
low-interference orbit recovers its feature-swapped co-winner, explaining
the six configurations at the equal-importance zero-exchange endpoint.
