# Coverage and projection audit for the exact algorithmic procedure

Date: 2026-12-06. Status: **analytic argument with explicit imported
dependencies; final independent implementation audit pending**. No practical
runtime bound or completed universal phase output is asserted.

## Six ordered charts cover positive-penalty global non-axis minimizers

For arbitrary `0<S<1, I>0, lambda>0`, put `m=min(1,I)`. A global minimizer
has loss at most `m*v`. At a non-axis minimizer its positive penalty gives

```
F1+F2 <= (F1+I*F2)/m < v.
```

The established sign and bias results in
`milestone-5-unequal-participation.md` therefore apply: interference is
negative, both optimal biases are positive, and the signal derivatives are
strictly negative. Bias uniqueness is the scalar theorem B2 in
`directive-foundations-2026-11-28.md`. These are imported global theorems,
not conclusions of the point experiments.

Order squared weights as `a=rho`, `c=rho*d^2`, with `0<d<=1`, and
interference magnitude `rho*d`. For the larger signal, the corners at the
origin, target endpoint and double endpoint are positive when its bias is
positive, since `rho>=rho*d`. Its only potential nonpositive corner is
`b-rho*d`. If this corner were nonnegative, optimal affine bias would be
`mu*(1-rho+rho*d)>=rho*d`. Replacing `rho` by `rho*d^2` only increases
that centered bias. Both coordinates would then have feasible optimal
affine biases. Their unweighted reconstruction sum would be at least `v`,
since

```
v*((1-a)^2+(1-c)^2+2*a*c)
  = v*((a+c-1)^2+1) >= v.
```

This contradicts the strict reconstruction budget. Hence the larger-signal
output is strictly in `++-+`, with `b=rho*d*f`, `0<f<1`.
For the smaller signal, its positive bias is split by the two ordered knots
`rho*d-rho*d^2` and `rho*d`, giving precisely `++--`, `++-+`, and `++++`.
The mixed chart cannot occur at `d=1` because its allowed positive-bias
interval is empty. At the first knot the common chart owns `g=0`; at the
second knot the affine chart owns the boundary. These half-open conventions
cover every interface once. The affine weak bias is determined uniquely;
there is no extra weak-bias coordinate to count as a continuous family.

Retain both assignments of original feature labels to strong/weak order.
At `d=1` retain only the first assignment. The common coordinate map remains
nonsingular there: its weak-bias derivative with respect to `g` is
`rho*d^2>0`. Thus equality of magnitudes does not create a lost variable or
justify discarding a fiber. The exact swap necessary condition in physical
labels is `(I-1)*(F2-F1)<=0`; at `I=1` it imposes no ordering at all.

The inverse-map proof and `inverse-event-transport.md` show that the inverse
equations reconstruct original stationary points with the correct loss.
The converse at global winners uses `D,N>0`, `Us,Uw<0`, so no division by
zero is hidden. This proves coverage of the **candidate representation**
under the cited global scalar results. It does not prove a conjectured
single orientation, uniqueness of every branch, or finiteness of the
minimizer set. Those assumptions are unnecessary for critical-value
selection and complete semialgebraic fiber recovery.

## Projection/lifting correspondence

The projection in `solver/threshold_cells.py` includes coefficients,
principal subresultant coefficients with derivatives, and pairwise
principal subresultant coefficients for the possible specialized leading
degrees. This corresponds to the Collins operator in Definition 2 and its
delineability criterion, Theorem 2, in Jovanovic and de Moura,
[Solving Non-Linear Arithmetic](https://dddejan.github.io/papers/jovanovic-ijcar2012.pdf),
IJCAR 2012, pp. 8–9 of the author-hosted text. That theorem is an imported
algebraic tool; it is not itself the MAIS classification.

The implementation's omissions require the following checks:

1. `polynomial_prefixes` retains each possible positive leading degree.
   A leading coefficient which is a nonzero constant can never vanish, so
   lower prefixes after that point cannot describe any specialization.
   Constant and identically zero fibers need no real-root sections.
2. `gcd_pivots` retains the resultant and higher principal coefficients.
   A nonzero constant resultant certifies coprimality at every specialization
   of that fixed-degree pair, so the early return is valid. Degree changes
   are handled by the separate retained prefixes, not this shortcut.
3. Factoring a projected polynomial and dropping constant factors preserves
   the sufficiency of sign invariance: signs of all factors determine the
   sign of their product, including zero. Original formulas are evaluated
   with their own coefficients, so constant signs are not guessed.
4. `roots` specializes coefficients exactly before deleting leading zeros.
   If all coefficients vanish, the polynomial is zero on that fiber and
   supplies no separating root; its atomic truth is still evaluated. The
   coefficient projection prevents a zero polynomial at one sample from
   silently becoming nonzero elsewhere in that parent cell.
5. `cells` sorts the union of distinct real roots and retains every root
   section and every intervening sector, including both unbounded sectors.
   Refining disjoint algebraic root intervals eventually supplies a sector
   sample because the roots are distinct. Odd indices denote sections;
   even indices denote sectors. These indices refer to whole parent cells,
   not floating-point samples.

On a connected parent cell the retained coefficients fix the specialized
degree. The derivative subresultants fix its number of distinct roots;
pair subresultants fix root coincidences between polynomials. The ordered
real root sections therefore do not appear, disappear or cross inside that
cell. Each lifted section or sector has constant signs for the input
polynomials. Induction over the finite projection tower establishes a
finite sign-invariant decomposition, including lower-dimensional cells.

`exact_event_cells.py` first checks freshness of quantified names, performs
only exact constant or constant-leading-linear simplifications, and then
evaluates existential/universal quantifiers by disjunction/conjunction over
the complete next-variable stack. Thus truth is constant on each returned
free-variable cell. Fixing an algebraic parameter prefix specializes a
singleton base; it does not replace that parameter by a numerical interval.

`algebraic_fiber_v2.py` stores full projection levels and parent root indices
for fibers beyond its finite enumeration cap. A positive-dimensional cell
is retained as a set. The older event evaluator's compact output is less
self-contained: it must be interpreted with its regenerated projection
tower. Integrating a uniformly self-contained output format remains work.

## Checks and limits

The exact controls in `projection-exception-controls-v1.json` exercise a
quadratic becoming linear, repeated roots, a polynomial nullified on an
exceptional fiber, and strict universal inequalities. False constant truth
claims and false closed formulas are rejected. The fiber controls additionally
exercise algebraic coefficients and positive-dimensional sets.

These checks support the implementation correspondence; they are not a
machine-checked proof of the determinant, resultant, algebraic-number, or
CAD libraries. Local projection caches are keyed by inputs and source
digests and checked for corruption; cache integrity is not independent
mathematical verification. The final audit must check the full dependency
chain and complete representative classification outputs.

The remaining completion obligations are practical integration of event
selection and ordered ray output, exceptional-case end-to-end validation,
and reconciliation with the established global certificates. No unrestricted
anchor benchmark is required merely to establish the candidate-coverage
argument above.
