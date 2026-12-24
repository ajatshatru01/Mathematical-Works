# A limiting obstruction for affine singular global winners

Status: **verified polynomial identities and analytic limiting exclusion**.
This is not a model-wide singularity exclusion or a quantified finite-q cover.

Use the coordinates and global necessary conditions of
`affine-singularity-reduced-proof.md`. Put f=1-h and q=1-S.
Consider any sequence of positive-penalty affine-weak non-axis global winners
whose physical Hessians are singular, including the affine activation seam.
There cannot be such a sequence with

    q -> 0, d/q -> y0 > 0, f/q^2 -> z0 < infinity.

No assumption that the importance or penalty stays away from its parameter
boundary is imposed. The scaled limits in this statement are essential.

## Exact identities

The initial scaling f=q*z gives

    F(q,d,1-q*z)=q^2*G(q,d,z),
    G(0,d,z)=82944*z*(2*z-d).

Here F is the degree-41 fold factor, whose vanishing is necessary for a
singular physical winner. This identity suggests examining the simultaneous
small-d corner; it alone gives no exclusion near either limiting zero.

In the further scaling d=q*y and f=q^2*z, the following are the lowest
nonzero powers of q of the stored exact polynomials. The coefficients are
polynomial functions of y,z, so the normalized remainders converge uniformly
on every compact set of scaled coordinates.

| Polynomial | Power of q | Leading coefficient |
| --- | ---: | --- |
| Importance numerator | 2 | -6(8z-1) |
| Importance denominator | 2 | -24y |
| Weak feasibility W | 2 | (1-2y)/2 |
| First axis gap numerator | 3 | -6(4y-8z+1) |
| Second axis gap numerator | 7 | -18y^2(8yz-2y-16z^2+10z-1) |
| Fold F | 4 | 648(256z^2-128yz+28y-136z+13) |

`check_affine_double_boundary.py` verifies these coefficients by two exact
polynomial constructions. The physical interpretation and signs of the
numerators are those already proved in the reduced affine map. No denominator
is divided out at q=0: inequalities are first valid at each positive q,
then passed to the limits after division by positive powers of q.

## Limiting contradiction

Write y=y0, z=z0 and x=8z-1. Importance positivity, weak feasibility and the
first axis comparison imply

    0<y<=1/2, 0<=x<=4y<=2.

Singularity and the second axis comparison imply respectively

    T=4x^2-9x-16xy+12y=0,
    P=-x^2+3x+4xy-4y>=0.

If x=0, T=12y>0, a contradiction. If 3/4<=x<=2, then

    T=x(4x-9)+4y(3-4x)<0,

again a contradiction. Thus 0<x<3/4. The exact identity

    (3-4x)P-(x-1)T=-2x^2

now contradicts P>=0 and T=0. This proves the claimed absence of such a
sequence. The checker rejects the identity with its right-hand sign reversed.

The axis comparison is essential: x=y=1/4 satisfies T=0 and the other
limiting bounds, but P=-1/16. Thus this argument excludes limiting global
winners, not every algebraic fold. This example is in the limiting system;
it is not a claimed physical stationary configuration at q>0.

By compactness, for every delta>0 and finite M there is an epsilon>0
excluding these singular global winners when

    0<q<epsilon, delta<=d/q<=M, 0<=f/q^2<=M.

This argument does not supply epsilon numerically. In the closed limiting
system x=0 forces y=0, so the further degenerate corner d/q->0 remains.
Unbounded scaled coordinates, finite-q regions, the other output chambers,
and their interfaces remain separate obligations. The result must not be
used to delete any unresolved finite box without a uniform remainder bound.

Evidence: `certificates/affine-boundary-scaling-v1.json` and
`certificates/affine-double-boundary-v1.json`. Both contain source and map
hashes, exact identity data, and deliberately false identity controls.
