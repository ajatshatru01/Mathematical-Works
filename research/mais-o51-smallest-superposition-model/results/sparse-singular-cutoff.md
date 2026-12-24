# An explicit bound for the sparse singularity exclusion

**Verified analytic corollary, final independent review pending.**
The conclusion of sparse-singular-limit.md holds for

    0 < 1-S ≤ 2^(-52345220860160521584590750482433).

This height bound is deliberately conservative. It is not a practical
subdivision scale. It does not certify the intervening sparsity range.

## Four real shape variables suffice

Apply the sparse proof to the following larger necessary set. Fix
q=1-S in (0,1/2), and use d in (0,1) and normalized biases u,v in (0,1)
in units of the interference. Require v>1-d for common, v<1-d for
mixed. Use the two physical scalar squared prediction moments M_i
and signal derivatives B_i of finite-minimizing-fibers.md at signals
1/d and d and biases u and v. In this note the symbols A_i,B_i denote
these two moments multiplied by D=12d². Define

    X=∂u A1, N=∂u B1, T=X/N, t=1/T,
    P_i=N(d∂d-2)A_i-X(d∂d-2)B_i,
    U=P_1, V=-P_2, w=U/V,
    R=B1 V+B2 U, M=A1 V+A2 U, Z=XR-2NM.

Require X,N,U,V,Z positive. The signs of U,V follow at a winner
from strict signal derivatives. Bias, ratio and scale stationarity
give the displayed T,w and the oriented penalty λ=Z/(4DVN).
The constant C in the scaled zero-level loss is RN/(2DVX).
These are the same scalar identities used in the strict band audit.

Use dummy variables (e,y,j,k) for ratio, inverse interference, and
biases. Hats indicate evaluation at those dummy coordinates with q
unchanged. For example Mhat uses the dummy moments but the frozen
values of U,V. Form

    G = Dhat R N² y² - 2 D X N y Rhat + 2 D X N Mhat + Dhat X Z.

This equals the zero-level difference
C y² - y Rhat/(Dhat V) + Mhat/(Dhat V) + 2λ multiplied by
2 Dhat D V X N. Evaluate G and its derivatives up to order four
at (d,T,u,v) and multiply each by N². All are integer polynomials.
Require zero value and gradient. In the Hessian H require positive
definiteness of the transverse (y,j,k) block J by leading minors.
This restriction retains all singular winners by the transverse theorem.
Let n be (det J, -adj(J) H_transverse,e). Require Hn=0,
G3[n,n,n]=0, and

    det(J) G4[n,n,n,n] - 3 bᵀadj(J)b ≥ 0,
    b=G3[n,n,transverse].

Here G3,G4 are the scaled derivatives. These conditions ensure
nonnegative fourth coefficient on every smooth curve tangent to the
kernel, by minimizing over transverse acceleration. A longitudinal
acceleration does not contribute because the kernel cubic vanishes.
Hence the profile tests in the sparse proof apply in any nonsingular
coordinates, including after positive smooth rescaling of the loss
difference. A negative fourth coefficient on one such curve is
incompatible with these tests even without assuming global optimality.

Put a=t/d and c=td. Require 1/4≤a≤1/S, each physical bias at most
q/(2S²), and the ratio bounds of ordinary-interior-comparison.md.
When c≤1 require w(1-c)²≤1, and if also a≤1 require
(1-a)²≤2wc. For t≤1/8 require w≥q/64. Indeed then c≤1/16,
and on the double-uniform event with target at least 1/2 the strong
prediction is active except possibly at an endpoint. Its variance gives
qt²/24≤2wc/3, as in the sparse proof. All these inequalities are
necessary at a global winner. Clear positive denominators.

The sequence argument in sparse-singular-limit.md uses only these
conditions. In particular the near-axis consequences a→1,
w≤1+O(t²) and w≥q/64 are available directly. The other compactness
bounds, transverse profile tests and stationarity are included. Thus
this four-variable semialgebraic set has empty fibers for all small
enough q, without needing to quantify over global competitors.

## Quantitative endpoint argument

Use the pair (total degree, log2 bound for the sum of absolute integer
coefficients). Multiplication adds pairs, and addition of m terms takes
coordinate maxima with ceil(log2 m) added to the second entry.
The scaled moments have bounds (12,16) by direct expansion. X,N
use (12,20), and the operator d∂d-2 on the moments uses (12,21).
Four dummy differentiations cost at most 16 bits because each dummy
exponent is at most 12. Replacing powers y^i by X^i N^(2-i) in
the differentiated expression adds at most (24,40).
The resulting jets are bounded by (86,164). The simple rational
side comparisons above fit within (256,512) by substitution.
The cubic and reduced quartic estimates, including the adjugates,
give a joint bound (1376,2660). See sparse_limit_height.py for the
term counts. No polynomial projection was run.

For completeness, eliminate one variable at a time by the following
sign-invariant construction. Include all coefficients of each polynomial
and each pairwise product. For every possible positive specialized
degree include all minors of the Sylvester matrix of the truncated
polynomial at that degree and its derivative. Over a connected base
cell where these signs are fixed the degree is fixed or the polynomial
vanishes identically. For nonconstant fibers the rank fixes the gcd
degree, hence the number of distinct complex roots. Locally disjoint
small disks around the distinct roots must each retain their root
multiplicity by continuity. Constancy of the distinct count prevents
splitting. Conjugation therefore preserves the real root count.
Pairwise products prevent previously coincident roots separating.
The ordered real sections and intervening sectors consequently have
constant signs and are connected over each connected base cell.
This proves the lifting assertion inductively, including nullified
inputs, and preserves truth of the existential fiber condition.

From (m,b) each product has degree ≤2m and norm ≤2^(2b).
A derivative costs a factor ≤2m. Each minor has size at most 4m.
Bounding the factorial by (4m)^(4m) gives the next pair

    m' = 8m²,
    b' = 4m [2b + bit_length(2m) + bit_length(4m)].

Three projections suffice. The last b is
52345220860160521584590750482432. Any nonzero integer univariate
polynomial in this list, after removing its power of q, has constant
term of magnitude at least one. At 0<q≤2^(-b-1) all other terms
together have magnitude at most 1/2. Thus no nonzero projection
polynomial has a root there. The empty-fiber conclusion near zero
holds on this entire interval by sign invariance.

Replay sparse_limit_height.run() and check_sparse_limit_reports.run()
from experiments. Their reports are sparse-limit-height-v1.json and
sparse-limit-reports-v1.json in certificates. The second binds the
three input reports to their source files and rejects three understated
bounds. Logs are sparse-height-1 and sparse-limit-hashes-1.
