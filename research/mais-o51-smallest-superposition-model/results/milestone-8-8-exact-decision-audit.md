# Milestone 8.8 · Exact projection, lifting and decisions

**2026-12-24 · Verified under the stated arithmetic assumptions.** For
$0<S<1$, $I,\lambda>0$, [master §6](milestone-8-3-master-theorem.md)
gives a finite sign-invariant construction for the winner, value and event
relations. At rational or real-algebraic inputs the reviewed decision path
implements this construction subject to exact library operations and sufficient
resources. The graph also specifies arbitrary real parameters symbolically.
No finite machine encoding of all reals is assumed.

## 1. Imported assumptions and their domains

Sources checked on 2026-12-24. The arguments following each reference
explain its use for this problem.

- **Real sets and critical values.** Michel Coste,
  [Real Algebraic Sets](https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf),
  2005, Theorems 1.1 and 1.3, gives projection and finite Nash cell
  decomposition. Clear only denominators of known sign on each chart.
  Boolean operations and projection handle all quantifiers, including
  universal ones by complement. For fixed parameters partition the
  stationary locus on each chart into finitely many cells. On a cell a
  smooth path joins any two points by transporting a segment from open
  box coordinates. The derivative of the loss along that path vanishes
  by the chain rule, including matched interfaces. Thus there are finitely
  many critical values even if losing fibers have positive dimension.
  This justifies strict descent in the
  [inverse selection audit](milestone-8-5-selection-audit.md).
- **Complex projection.** The Stacks Project,
  [Chevalley's theorem, Tag 054K](https://stacks.math.columbia.edu/tag/054K),
  applies to the finite-dimensional affine coordinate projections here.
  The equations and the open condition on the ratio are constructible.
  The projections are quasi-compact and of finite presentation. On the
  affine line a constructible set of complex points is finite or cofinite.
  [8.7 §2](milestone-8-7-isolation-audit.md) also gives a direct
  elimination proof over the algebraically closed field, avoiding any
  need to infer physical solutions from generic scheme points.
- **Isolated roots.** Jan Verschelde,
  [MCS 563, Lecture 1](https://homepages.math.uic.edu/~jan/mcs563s14/lec01.pdf),
  University of Illinois Chicago, 2014, Theorem 4.2, bounds the isolated
  complex solutions of a square polynomial system by the product of degrees.
  The systems in 8.7 have four equations in four variables or three in three.
  Complex isolation precedes counting. The lifts have two or four distinct
  preimages at each physical root. Singular isolated roots and other
  components elsewhere are allowed. This supports both the original
  estimate and the [refined bound of 1,284](../certificates/milestone-8-7-count-v1.json).
- **Projection.** Dejan Jovanović and Leonardo de Moura,
  [Solving Non-Linear Arithmetic](https://dddejan.github.io/papers/jovanovic-ijcar2012.pdf),
  IJCAR 2012, §4.1, Definition 2 and Theorem 2, gives the Collins operator
  and the connected-region criterion. Clearing rational coefficients by
  positive integers preserves signs and zero tests. Sections 2–3 justify
  the reductions in the code and continuous ordering of the real roots.
- **Exact arithmetic.** The construction needs finite rational polynomial
  operations, real-algebraic isolation, exact comparison and sign. These
  are the ALG assumptions in the [register](milestone-8-2-theorem-register.md).
  Section 5 gives configuration and failure checks. Internal library
  correctness remains an assumption.

## 2. Projection including specialization

Order fixed algebraic inputs first, followed by varying free coordinates
and quantified variables in prefix order. The
[projector](../solver/threshold_cells.py) factors over the rationals,
projects in the last variable and retains lower-level factors. Constant
factors and powers need no separate cuts. Factor signs, multiplicities
and the constant determine a product's sign. Original atoms are evaluated
with their actual coefficients.

Assume inductively that projected factors have constant signs on a connected
parent. Every coefficient of a current polynomial in $t$ then vanishes
everywhere or nowhere there. Its specialized degree is fixed. If no
coefficient survives, the polynomial vanishes on the whole cylinder.
A nonzero constant has no section either. For a positive degree,
**polynomial_prefixes** includes the exact surviving polynomial.
Once a nonzero numerical coefficient is reached, no lower degree is
possible. For each retained degree the derivative is formed after
truncation. All candidate pairs of different input polynomials are
compared. These are the reducta needed on that parent.

**Why the pivots suffice.** Fix specialized polynomials $f,g$ of degrees
$m\ge n>0$ and write $d=\deg\gcd(f,g)$. At index $0\le j<n$ map
$(u,v)$, with $\deg u<n-j,\deg v<m-j$, to the coefficients of $uf+vg$
in degrees $m+n-j-1$ down through $j$. This is a square map of size
$m+n-2j$. Descending monomial bases give the transpose of the shifted,
truncated rows in **gcd_pivots**. At $j=0$ the determinant is the resultant
up to a fixed convention of sign.

For $j<d$ the pair $(g/\gcd(f,g),-f/\gcd(f,g))$ is a nonzero kernel vector.
At $j=d<n$, a kernel vector makes $\deg(uf+vg)<d$, so divisibility by the
gcd forces $uf+vg=0$. After dividing out the gcd, coprimality and the
strict degree bounds force $u=v=0$. Hence the first nonzero pivot gives $d$.
All pivots zero means $d=n$, equivalent to the final constant sentinel.
A nonzero constant resultant already forces $d=0$. The derivative of a
linear polynomial is a nonzero constant, so no pivots are needed for that pair.

Thus the specialized gcd degrees are invariant. For the self-derivative
pair this fixes the number of distinct complex roots in characteristic
zero. For two different polynomials it fixes the sum of the smaller
multiplicities at shared roots. A resultant alone could miss an increase
in this sum. For example, at $x=z=0$,

$$
 f=(t-1)(t-2)+x,\qquad g=(t-1)(t-v)+z
$$

always share 1 and also share 2 at $v=2$. For $(t-1)^2(t-v)+xt+z$ the
derivative gcd similarly jumps at $v=1$. In both cases the first pivot
vanishes along the entire line and the next detects the extra coincidence.

The [resultant](../solver/exact_resultant.py) and
[determinant](../solver/exact_determinant.py) paths preserve rational
coefficients. FLINT receives polynomial coordinates positionally, with
the eliminated variable first for resultants. Higher pivots use exact
fraction-free elimination. Row swaps change the sign. The Bareiss update
divides the cross-product of current minors by the previous pivot, as in
the bordered-minor identity. A missing pivot column gives zero and a
nonzero remainder raises an error. The independent tests use multiplication
by monomials and Berkowitz determinants, plus known root multiplicities.
Checkpoints were disabled throughout this audit.

## 3. From root counts to a cylindrical stack

At a base point take disjoint small complex disks around the distinct
roots of the union. Continuous coefficients and locally nonvanishing
leading coefficients keep all roots locally bounded. For any converging
sequence of base points extract converging tuples of roots after arbitrary
numbering and passage to a subsequence. Factorization of the limiting
monic polynomial gives exactly the old multiset. Thus each disk keeps
its multiplicity for each polynomial locally. Since each polynomial's
distinct-root count is fixed, no cluster can split. A real root remains
real by conjugation, and nonreal roots stay away from the real axis
by shrinking disks.

No new coincidence between formerly disjoint disks is possible locally.
Breaking an existing coincidence would strictly lower the pair gcd degree,
since multiplicities in each disk are fixed. Thus coincidences persist.
Connectedness propagates the local counts, ordering and incidence across
the parent. Sorting real roots gives globally continuous sections even
when complex roots could permute. Sections and intervening sectors are
connected over a connected parent. Each polynomial either vanishes
identically on such a cell or is continuous and nonzero there, hence has
constant sign. This includes lower-dimensional parents and singletons.

The implementation specializes first, deletes zero leading coefficients,
sorts distinct real roots and retains all sections and sectors. Odd
indices select roots, even indices select complementary open intervals.
With no roots the entire line has index zero. Between distinct algebraic
roots the rational upper bound on the left root and lower bound on the
right eventually separate under refinement. Their midpoint lies strictly
between. The exterior samples use offsets of one. Exact equality removes
repeated roots across polynomials as well as inside one polynomial.

## 4. Quantifiers and recovery of the whole answer

The [formula evaluator](../solver/exact_event_cells.py) and
[graph evaluator](../solver/exact_graph_cells_v2.py) require globally
fresh bound names disjoint from free coordinates. Negation exchanges
quantifiers and Boolean connectives. Pulling a quantifier across another
subformula is valid because its variable is absent there and the real
domain is nonempty. Opposite weak inequalities on $p$ and $-p$ give
$p=0$. A conjunct $cx+r=0$ eliminates an existential $x$ only for a
nonzero constant $c$. Simultaneous substitution respects other scopes.
This rule cannot divide by a parameter that might vanish.

Specializing a fixed algebraic prefix restricts the relevant parent
to a singleton. For the remaining variables, the tower in §§2–3
provides the same stack structure over each parent. At the last level
polynomial signs determine the matrix. By backward induction an
existential block uses disjunction and a universal block uses conjunction
over the corresponding stacks. The early evaluator only returns a Boolean
when truth follows without any unresolved atom. For example, one true
disjunct suffices. Returning early preserves the result under every
remaining quantifier since each domain is nonempty.

Free cells retain the root indices, section flags and polynomial tower.
The sample identifies an evaluation point. The indices refer to all
specializations over the parent. At fixed base coordinates each additional
section contributes one choice, each sector one dimension. A cell consisting
only of sections above the base therefore counts once, even at repeated
roots. A sector gives a continuum. The fixed prefix and chosen base
coordinates are excluded from the fiber dimension. The
[ray driver](../solver/complete_exact_ray_v4.py) refines the graph by all
event cuts in exact order. [8.6 §4](milestone-8-6-disappearance-audit.md)
verifies the phase and event predicates, boundary signatures and use
of open intervals. The original physical labels are recovered from the
winning cells. Extra cuts for labels are allowed only in free coordinates.

## 5. Arithmetic and fallback

The [input reader](../solver/disappearance_selector.py) accepts rational
text or an integer polynomial in descending coefficients and a one-based
index into its distinct real roots. Repeated roots count once. The
[box reader](../solver/exact_root_input.py) separately requires exactly
one tuple in the whole closed box. A unique projected coordinate would
be insufficient. Z3 algebraic terms are retained in exact form, including
when converted to fixed real parameters for CAD. The checks require
**algebraic.zero_accuracy** equal to 0 and **pp.decimal** false.
The [Z3 parameter reference](https://microsoft.github.io/z3guide/programming/Parameters/)
documents the exact zero-test setting. Printed decimal approximations
are unsuitable as root identifiers. The 5,001-digit denominator test
uses Python's unlimited integer string conversion setting.

A satisfiable [decision](../solver/exact_real_decision.py) is rechecked
by exact substitution. An unsatisfiable answer relies on the exact
decision procedure. An unknown result invokes CAD. A fallback sample
must satisfy the original constraints. [Enumeration](../solver/algebraic_fiber_v2.py)
blocks tuples by requiring at least one changed coordinate. Once an
extra solution exceeds the cap, CAD starts from the original unblocked
constraints. A numerical proposal failure in the
[point entry](../solver/mais_classify_v3.py) can route the query through
the exact path. The tests force a proposal rejection and solver unknown
responses. The fallback computation itself runs unmodified.

Finite mathematical termination uses finitely many explicit polynomials,
degrees, reducta, determinant indices and cells. The root comparisons
terminate under ALG, and the strict descent route has finitely many
values by §1. This gives no practical runtime bound. Python recursion
and integer conversion limits, available memory and library failures
can still interrupt a run. Only completed answers with exact settings
are covered. The unrestricted non-axis benchmark remains unrun.

## 6. A model-specific check with an independent answer

For $S=1/2$ take weights $(\sqrt r,-\sqrt r)$ and both biases $r/2$
with $r>0$. Both outputs have common corner signs. The conditional
primitive from [8.4](milestone-8-4-coverage-audit.md) gives the same
single-output loss for each,

$$
 F(r)=1/6-(353/768)r+(343/768)r^2 .
$$

With $A=\min(1,I)5/48$, write
$D=(1+I)/6-A$, $B=(1+I)353/768$, $G=(1+I)343/768$. All are positive.
The trial minus axis loss is $D-Br+(G+2\lambda)r^2$. Completing the square
gives the strict improvement interval $0<\lambda<c$ where

$$
 c=\max\{0,(B^2/(4D)-G)/2\}.
$$

Below a positive $c$ there are two positive equality scales, at $c$
one double scale $2D/B$, and above it none. For $c=0$ no positive
penalty permits equality. The production domain and axis predicates
were used with the independently checked trial polynomial. Both the
quantified strict comparison and the free equality graph were decomposed
and reconstructed over the six complete rays with
$I=1/2,9/10,10/9,1,\sqrt{9/10},\sqrt{10/9}$. All endpoint, count
and reciprocal checks matched. At $I=1$ this gives $c=1291/90112$
and $r=176/353$. This is a lower bound on the global threshold.
Other weight ratios and biases are outside this fixture.

## 7. Evidence and replay

| Checker and receipt | Accepted evidence |
|---|---|
| [Projection](../experiments/check_m8_8_projection.py) · [receipt](../certificates/milestone-8-8-projection-v1.json) | 595 multiset pairs, 34 derivative pairs, four determinant cases and five symbolic families with FLINT and SymPy |
| [Lifting](../experiments/check_m8_8_lifting.py) · [receipt](../certificates/milestone-8-8-lifting-v1.json) | 17 root stacks, four free graphs and 14 truth tests, including quantifier reversal, nullification and separation by $10^{-60}$ |
| [Arithmetic](../experiments/check_m8_8_arithmetic.py) · [receipt](../certificates/milestone-8-8-arithmetic-v1.json) | Algebraic round trips, root boxes, seven direct versus forced fallback decisions and 16 rejected inputs |
| [Rays](../experiments/check_m8_8_rays.py) · [receipt](../certificates/milestone-8-8-rays-v1.json) | Six restricted comparisons, 42 strict-comparison cells and 238 equality cells |

All four checks replayed. Their 48 adverse cases include dropped cuts,
changed endpoint conventions, damaged indices, ill-scoped variables,
ambiguous root boxes and invalid inputs. The general conclusion uses the
proof above. These finite cases exercise the implementation.

Run from the problem directory in PowerShell. The replays used Python
3.13.4, SymPy 1.14.0, python-flint 0.9.0, z3-solver 4.16.0.0 and NumPy
2.5.5. No random search or tolerance decides any check.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
foreach ($job in @('projection','lifting','arithmetic','rays')) {
    $logs = "experiments/output/m88-" + [guid]::NewGuid().ToString("N")
    & $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B -X int_max_str_digits=0 "experiments/check_m8_8_$job.py"
    if ($LASTEXITCODE -ne 0) { throw $job }
}
~~~
