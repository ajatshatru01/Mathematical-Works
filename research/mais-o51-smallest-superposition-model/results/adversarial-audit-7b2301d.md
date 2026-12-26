# Adversarial review of the MAIS-O51 proposed solution

**Target** Git commit 7b2301d, full object ID in the [audit record](../certificates/adversarial-audit-7b2301d.json). This internal AI-assisted review covers the four conclusions and supporting examples of the [master theorem](milestone-8-10-master-theorem.md). No change to the reviewed proof or new Lean work enters this check. The fresh scripts are additional review material.

**Verdict.** No counterexample to conclusions I–IV was found in this review. The evidence supports drafting a manuscript presenting an exact implicit solution for review. Independent acceptance, a fully evaluated parameter atlas, full Lean verification, optimality of the numerical count bound, and correctness of every software implementation remain **unverified**. This audit does not assign a probability of correctness.

## The main scope issue

The [official statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md) illustrates antipodal storage with equal and opposite weights. Distinguish three predicates for a positive penalty.

1. Every winner is off axis, equivalently the minimum is strictly below the best axis cost.
2. Some winner has $w_1w_2<0$. This also includes coexistence at a positive cutoff.
3. Some winner has $w_2=-w_1\ne0$. The equal-magnitude condition is an extra equation.

**Disproved identification.** Predicates 2 and 3 are inequivalent. For $S=3/5,I=9/10,\lambda=1/40$, the feasible tuple $(9/10,-7/10,9/100,3/20)$ beats every axis by $372094489/252105000000$. Both outputs are in the common chamber. The independent polygon calculation below verifies the two losses and margin. Existence and sign exclusion now give predicate 2. At equal magnitudes the optimal biases coincide by scalar uniqueness. The fixed-product derivative would be $(1-I)F_\alpha$, nonzero by the negative signal derivative. This excludes predicate 3. The witness itself need not minimize.

**Manuscript requirement.** Define $C$ as disappearance of two-feature storage, state whether the endpoint is included, and give the literal equal-and-opposite answer separately. In the graph impose $\sigma=-1,a=t$. For $I\ne1$ this set is empty. At $I=1$ the [existing six-row classification](milestone-8-9-case-reconciliation.md) gives the following consequences, conditional on its earlier global comparisons.

| Sparsity | Positive penalties admitting a symmetric off-axis winner |
| --- | --- |
| $0<S\le S_2$ | Empty |
| $S_2<S<S_x$ | $(0,T]$ |
| $S_x\le S\le S_B$ | $(0,C]$ |
| $S_B<S<1$ | $(0,T]$ |

Here $T$ is the interior exchange, and the named boundaries are defined in the [equal-importance proof](milestone-4-complete.md). At $S_B$ the symmetric orbit participates in the ten-configuration tie. For sign-orbit counts an asymmetric pair and its feature swap contribute two orbits. The historical wording “positive-interference coexistence” in that proof must mean positive magnitude $|w_1w_2|$. A positive signed product would contradict the sign theorem.

## Adversarial checks by conclusion

### I. Domain and attainment

**Verified deduction.** The four mixture components, two free biases, feature weights and penalty agree with the question. For zero signal the best constant is $q/2>0$, forcing the dropped bias uniquely. The local [problem notes](../PROBLEM.md) suggest nonuniqueness of that bias, which is **disproved** at an optimal axis. At two zero weights the lower bound $(1+I)v$ exceeds $A$. An active axis reconstructs its continuous target exactly only with unit squared weight and zero bias.

Global coercivity fails on the negative-bias plateau. The argument needs only the closed sublevel through $A$. Each individual error there is at most $v$. The scalar bound at signal above one gives $(\alpha-1)/(\alpha+1)\le\sqrt{3v/q}<1$, bounding both signals and their geometric mean. An output killed everywhere would cost $q/3>v$. The double atom bounds each positive bias. These arguments apply for each fixed interior $S$, with no uniform bound assumed as $S$ approaches an endpoint.

### II. Global selection, signs and multiplicity

**Verified algebraic checks.** [Polygon integration](../experiments/audit_polygon_loss.py) starts with the zero-prediction error. On the active part of each face it adds the integral of predicted residual squared minus target squared. For an affine function with vertex values $u_i$ on a simplex with $n$ vertices, the uniform mean square is $((\sum u_i)^2+\sum u_i^2)/(n(n+1))$ by barycentric integration. The square is clipped in counterclockwise order and triangulated. Edge lengths and signed triangle areas supply the measures. This bypasses the master proof's differentiation of the prediction moment. A missing double atom was rejected. All 12 closed scalar extensions agree identically. First derivatives in signal, interference and bias agree across 12 adjacent joins and both simultaneous middle-corner degeneracies. Denominators require nonzero interference, so axis recovery stays separate.

**Verified deduction under the cited comparisons.** Each sign gives an open physical chart with $a,t>0$. At seams the matching derivatives permit unconstrained stationarity. Although some of the 72 combinations can be redundant, none creates a spurious cheaper value because its real domain constraints reconstruct an actual tuple. Testing “attained and no cheaper candidate” together with the axis bound is sufficient by attainment. This argument survives even if isolation were removed.

The sign reduction needs the strict unweighted budget $F_1+F_2<v$, which follows by division by $\min(1,I)>0$ and the strictly positive off-axis penalty. An improving **sum alone** at equal importance would be insufficient. The coordinatewise nonworsening comparisons in the [selection audit](milestone-8-5-selection-audit.md) give strict improvement in at least one coordinate at fixed magnitudes. Reversing one weight changes both interference signs. The replay used the corrected T38 identity and covered 16 residual sign cases. The negative-sign bias uniqueness proof uses the atom at the right endpoint. It cannot simply be transferred to positive interference. The affine bias can be eliminated at the seam because its derivative vanishes there.

**Verified under the isolated-root bound.** The [second fresh check](../experiments/audit_polygon_isolation.py) derives the equations from clipped polygons, without reading the existing supports or leading-form receipts. It checks nonvanishing coefficients after $S=m/(1+m)$, introduces a separate maximum for every equation and asks for a weight vector with at least two maximizers per equation outside the listed patterns. Z3 found no such vector. Each of three omitted-pattern controls was satisfiable. All nine leading cancellations and their contradictions were checked symbolically. This shares SymPy and Z3 with earlier work.

The finite-or-cofinite step concerns the complex projection with nonzero ratio. At a fixed positive ratio, a diverging scale inverse forces bounded common biases by the limiting cubic. An unbounded mixed bias instead produces quadratic growth in the cross moment, contradicting the linear scale term. At diverging ratio, the projection of log magnitudes onto within-group exponent differences stays bounded. Removing this bounded part preserves strict separation of lower terms. This justifies the finite weight test even for sequences without fixed power laws. Constant monomials and nonnegative bias exponents allow the zero-coordinate replacement. The four contradictions use the strict level inequalities, positive sparsity and positive relative importance.

The new degree calculation gives $(5,5,6,4)$, $(5,4,6,4)$ and $(5,5,4)$. The lifted points are isolated over the complex numbers, the hypothesis needed for [Verschelde, Theorem 4.2](https://homepages.math.uic.edu/~jan/mcs563s14/lec01.pdf#page=5). With two, four and two lifts and one, two and two assignments the orbit bound is $300+240+100=640$. Adding at most two axis orbits and both signs gives 1,284. A singular Hessian alone would give no such isolation guarantee.

### III. Cutoff and participation

**Verified deduction.** For $j\le1$ apply the scalar lower bound with truncated signals $a_0,c_0$. Subtracting $jv$ at penalty $jv$ leaves at least $v[(1-a_0-jc_0)^2+j(1-j)c_0^2]$, with strictness off axis. The strict improvement set is downward closed and open to the right by persistence of each fixed witness. The supremum convention with zero handles an empty set. A tie above it would give a strict improvement at an intermediate positive penalty. A tie exactly there need not exist off axis.

For the strict upper bound, coexistence rules out equality with $jv$ by the strict tail. Otherwise compactness forces approaching winners toward the optimal axes. After exchange at equal importance, $a\to1$, $t\to0$ and the weak bias tends to the positive mean. The affine weak loss is at least $v[(1-t^2/a)^2+t^2]$. On $X\ge\delta$ the active strong output has conditional residual variance $t^2v$. Dividing only before taking the limit, then sending $\delta$ to zero, gives $2C\le(j-q)v$. Feature exchange restores the original penalty by multiplying by $\max(1,I)$.

For the participation bound, paired uniform inputs separated by $2/3$ give summed loss at least $\min(x^2,2t^2/9)$. Integrating yields the stated factor $(1-\sqrt2/9)/54$ after the interval length is included. For the opposite inequality the polygon trial verifies the positive gain at equal importance identically in $S$. At $S=3/5,j=9/10$ the rational witness gives $C>1/40>7/300$, forcing coexistence by the preceding limit argument. No root approximation is needed for this inference.

### IV. Phase graph and exact selection

**Verified deduction under the stated exact arithmetic assumptions.** Denominators in the candidate charts have fixed positive sign. A finite first-order description gives semialgebraic parameter sets by [Coste, Theorem 1.1](https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf#page=6). The count bound allows lists with repeated physical labels but distinct tuples. The empty list must explicitly exclude every off-axis winner. Limits to an axis must use reconstructed weights because the positive first-weight chart can become singular.

Degree drops require specialized prefixes. A nullified polynomial adds no cuts. For gcd degree $d$, the reduced pair gives a nonzero kernel at each pivot below $d$. At $d$ a kernel would give a polynomial of degree less than $d$ divisible by the gcd, hence zero. The multiplier bounds then force both multipliers zero. This fixes distinct-root counts and pairwise coincidences. With disjoint disks around old roots, a split would increase the distinct count and a lost coincidence would lower the pair gcd degree. Ordered real sections therefore persist over connected parents. Backward Boolean evaluation must include sectors and sections, including the unbounded sectors. A sector in a winning output would contradict finite fibers. This does not constrain auxiliary quantified witnesses.

**Implementation limits.** The formula for the minimum, the output of a graph generator, and a completed solution of a specific graph are different objects. The unrestricted general-selector benchmark is still unrun. Exact root, comparison and sign routines are trusted dependencies. The [event audit](milestone-8-6-disappearance-audit.md) correctly warns that the program's dimension_change field compares label–dimension pairs. A label change can set it even though the actual winning fibers are finite throughout. Use the physical counts and explicit event predicates.

## Worked cases and verification boundary

**Verified in this run.** All 25 Milestone 8 jobs succeeded on a fresh copy from Git objects. These included the 72 chart checks, 16 sign cases, singular seam replay, exact leading forms, degree calculations, projection, arithmetic, the five fixed cases and ray reconciliation. The final check rejected 16 false claims. The fresh polygon calculation also recovers the half-slice reduced objective, degree-seven equation, unique root in $(0.18,0.19)$, and fixed-scale trial polynomial. Stationarity in that slice alone would not exclude competitors.

The M7 completion checker validated the historical receipt and rejected eight corruptions or false claims. Nine out of its 109 jobs were separately recomputed, including the low exchange, activation, upper ray and threshold. The remaining 100 jobs, including the full low-ray panel sweep, rely on earlier evidence. The six equal-importance rows were checked for correspondence and count conventions. This was not a fresh reconstruction of every historical exclusion tree. Neither the passing tests nor the local review constitute external mathematical peer review.

**Reproducibility finding.** A Windows subdirectory ZIP export changed line endings in DEPENDENCIES.md. The bytes agreed after CRLF normalization. The audit used a separate copy verified against all 1,300 Git blob identifiers and 183 frozen input digests. All relative links found in the 65 Markdown documents reached recursively from the master proof resolved. Preserve byte identities when sharing. Do not relax digest checks to accommodate converted files.

## Reproduction

Use the [pinned environment](../README.md) and the reviewed commit for the existing replay drivers. The two fresh audit programs accompany this report. Run from the problem directory in PowerShell with the repository virtual environment. Each run uses a new log directory. No random search or floating-point tolerance decides the fresh algebraic tests.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
& $py -B -X int_max_str_digits=0 experiments/replay_m8_assembly.py
if ($LASTEXITCODE) { throw "Assembly replay failed" }
foreach ($name in @("check_m7_completion","audit_polygon_loss","audit_polygon_isolation")) {
    $log = "experiments/output/" + [guid]::NewGuid().ToString("N")
    & $py -B solver/run_instrumented.py --log-dir $log --interval 1 -- $py -B -X utf8 -X int_max_str_digits=0 "experiments/$name.py"
    if ($LASTEXITCODE) { throw $name }
}
$id = [guid]::NewGuid().ToString("N")
& $py -B solver/run_instrumented.py --log-dir "experiments/output/log-$id" --interval 2 -- $py -B experiments/replay_m7_export.py "experiments/output/run-$id" --workers 3 --only low-exchange activation assembled reconstruction lowthreshold upperray activationband sweep join
if ($LASTEXITCODE) { throw "Selected comparisons failed" }
~~~
