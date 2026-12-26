# Milestone 9.9 — Soundness of sign covers and root certificates

**Verified in Lean at the scope of the [9.9 plan](milestone-9-1-baseline.md).**
The proofs apply in every finite dimension. A generator may propose rational
data, a subdivision or a preconditioner. Only the data checks **together with**
the stated Lean identities justify a conclusion. No Python result, packed
array, floating-point bound or external solver verdict enters the proof.

This branch depends on [9.2](milestone-9-2-specification.md).
Its terms, formulas and algebraic-number predicates come from
[Exact.lean](MaisO51/Exact.lean). The interfaces below replace the relevant
operations of the earlier generators. No soundness claim is made for
their source code, JSON readers or historical outputs. Specific sign
exclusions and root identifications remain unverified in Lean until
instantiated in 9.10 and 9.18. The general elimination algorithm is 9.17.

## 1. Exact signs and covers

[SignCover.lean](MaisO51/SignCover.lean) addresses the disjunction in the
[sign proof](../results/milestone-4-sign-exclusion.md), the
[residual substitutions](../experiments/check_positive_residual.py) and
the [closed subdivision rule](../experiments/check_symmetric_threshold_band.py).

| Source requirement | Formal statement and boundary review |
|---|---|
| Integer polynomial on a rational box | `term_enclosure` bounds `evalTerm x f` for every real point satisfying `InBox`. Variables use the specified interval, integers are differences of naturals, addition uses endpoints, multiplication takes extrema over all four products. `interval_factor` treats both signs. |
| Exact weak or strict order | `interval_order` and `interval_strict` conclude the corresponding `Holds` propositions. `signPass` uses $0\le l$ or $0<l$ respectively. Zero fails strict acceptance. Negating a term reverses the requested sign. |
| Every point satisfies some test | For $f:\mathrm{Fin}\ m\to\mathrm{Term}\ n$, `cover_sound` gives a nonempty domain and $\forall x\in B,\ \exists j,\ f_j(x)>0$ in strict mode. Weak mode replaces $>$ by $\ge$. The index may change with the point. `strict_exclusion` rules out simultaneous nonpositivity. |
| Complete adaptive cover | `AcceptCover` requires ordered root endpoints, `treeCheck` and `TreeIdentity`. Every split names one axis and an in-range rational cut. Both children are computed from the parent. `split_closed` includes the cut on both sides. There is no constructor for an omitted or unresolved leaf. |
| Bernstein coefficient sign | A `ControlNet` is a finite tree of affine interpolations. Repeated axes encode de Casteljau steps. `net_lower` bounds it below by the least rational coefficient, including endpoints. A zero-width coordinate has blend parameter zero. `TreeIdentity` requires a proof that the selected polynomial equals that net throughout its leaf. Direct interval leaves need no extra identity. |
| Cancel factors on the residual domain | `positive_clearing` transfers strict sign, weak sign and equality only for a strictly positive multiplier. A downstream proof must establish this hypothesis where cancellation occurs. |
| Ordered corner distances | `six_orders` and `distance_factors` directly cover three positive distances at most one in all six orders as $(r,ru,ruv)$ with $r,u,v\in(0,1]$. Equal distances give allowed ratios of one. `residual_strip` proves $xy\le q<2xy$, $xy>0$ implies $q=xy(1+u)$ with $0\le u<1$. |

Two actual covers test the interfaces. On $[-1,1]$ the split at zero
chooses $1-2x$ on the left and $1+2x$ on the right. Using the left
test twice fails. The second cover proves positivity of $x^2+2$ via
the quadratic net $(3,1,3)$. A constant net of nine passes the coefficient
test alone but fails the required identity at zero. Lean also rejects
a reversed root box and distinguishes weak from strict sign at zero.

## 2. Contraction and uniqueness

[RootBounds.lean](MaisO51/RootBounds.lean) proves the row conditions used by
the [physical box calculation](../solver/interval_stationary_replay.py)
and the [equal-radius calculation](../experiments/check_unequal_internal_exchange.py).
Let $F:\mathbb R^n\to\mathbb R^n$, $W$ an injective continuous linear map,
$G(x)=x-WF(x)$ and $B=[c-r,c+r]$ coordinatewise. All coordinates of the
data $c,r,e,M,K$ are rational.

| Check or obligation | Meaning in Lean |
|---|---|
| `rootCheck` | $r_i>0$, $e_i,M_{ij}\ge0$, $\sum_j M_{ij}\le K$, $0\le K<1$, $e_i+\sum_j M_{ij}r_j<r_i$ for every row. The last inequality checks strict self-mapping independently of the rate. |
| `CenterBounds` | $\lvert G_i(c)-c_i\rvert\le e_i$. |
| `RowBounds` | For every row a derivative exists on the whole closed box and its values on the coordinate vectors have absolute value at most $M_{ij}$. `newton_derivative` and `jacobian_rows` derive this from $I-WJ_F$ when a Jacobian of $F$ is supplied. |
| `linear_row` and `row_difference` | Expansion in the coordinate basis and the scalar mean value theorem on a convex segment give $\lvert G_i(x)-G_i(y)\rvert\le\sum_jM_{ij}\lvert x_j-y_j\rvert$. The intermediate point may depend on the row. |
| `strict_image` and `rows_lipschitz` | The image lies strictly inside each face, and the sup-norm Lipschitz constant is at most $K$. For a common radius $r$, the face test is $e_i/r+\sum_j M_{ij}<1$. |
| `fixed_in_box` and `certified_root` | The closed box is complete and contains the center. Banach's theorem gives exactly one fixed point. Injectivity of $W$ gives equivalence to $F(x)=0$. The unique root lies strictly inside every face. |
| `same_isolated_root` | The [identification step](../experiments/reconcile_independent_fixed_roots.py) needs two actual roots of the same equations in one uniqueness region. Containment places the reconstructed point in that region. Overlap alone gives no such guarantee. |

[RootCertificates.lean](MaisO51/RootCertificates.lean) supplies a finite
arithmetic check for both analytic bound obligations. `FractionIdentity`
requires $vD=N$ in the original term semantics. `absCheck` verifies a
strictly positive lower bound for $D$ and both inequalities bounding
$N$ by $\pm uD_{\rm low}$, with $u\ge0$. `intervalRootCheck` uses the
center singleton for the displacement and the whole box for derivatives.
`RootIdentities` identifies the fractions with the true displacement
and coordinate derivatives. `interval_root_sound` takes this proof,
the Boolean check and injectivity of $W$ to the same unique interior root.
It makes no claim about roots outside the box, positive definiteness,
chamber membership or global minimality.

**Exact example.** For $F(x)=(x^2-2)/3$, $W=1$ and $B=[1,2]$ the
center is $3/2$, the displacement is $-1/12$, and the derivative of
$G$ is $(3-2x)/3$. The bound $1/3$ gives image radius at most
$1/12+(1/3)(1/2)=1/4<1/2$. `sqrt_represents` recovers a witness of
the 9.2 open-interval predicate `Represents` for coefficients $(-2,0,1)$.
The negative examples reject a denominator crossing zero, rate one,
contact with a face, zero radius and a negative matrix bound. A zero
preconditioner for the constant system $F=1$ gives a false fixed point.

## 3. Replay

Run in the problem directory with the shared pinned Lake project.

```powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_9_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean failed in $run" }
& $py -B -X utf8 experiments/check_m9_9_certificates.py --run-dir $run
if ($LASTEXITCODE -ne 0) { throw "Certificate audit failed" }
```

The [driver](../experiments/run_m9_9_lean.py) rebuilds the seven 9.2
jobs including the generated audit, then the three new modules. Lean
4.19.0 treats warnings as errors. The driver records the compiler,
elapsed time, CPU, current and peak memory, output, errors and exit
status per job. The [audit](../experiments/check_m9_9_certificates.py)
replays the [specification receipt](../certificates/milestone-9-2-spec-v1.json)
and compares the [9.9 receipt](../certificates/milestone-9-9-certificates-v1.json).

The 95 new named declarations include 49 theorems. Axiom inspection
allows only `propext`, `Quot.sound` and `Classical.choice`. These
support extensionality, quotient types and classical existence arguments
in Mathlib. The rational checks are finite. The existence proof supplies
no executable real root extractor.

The 39 audit controls remove 29 clauses, corrupt four conditions, introduce
a proof placeholder, forge two axiom reports and truncate three transcripts.
Additional exact checks exercise nine interpolation points, 512 distance
triples and the example's image bound. There is no sampling of unknown
roots, tolerance or random seed. The Lean theorems provide the universal
claims.
