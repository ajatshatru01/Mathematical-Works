# MAIS-O51 · Lean baseline and proof obligations

**Milestone 9.1 · 2026-12-24.** Verified for the algebraic statements
in [MaisO51.lean](MaisO51.lean). The [master theorem](../results/milestone-8-10-master-theorem.md)
remains **unverified in Lean**. This document supersedes the scope and
inventory in the [historical correspondence](source_correspondence.md)
for planning. All earlier sources retain their original bytes.

## 1. Build and trust boundary

The shared Lake environment uses Lean 4.19.0 and Mathlib revision
c44e0c8ee63ca166450922a373c7409c5d26b00b. The standalone problem
file sits outside the shared default target. The audit invoked that
toolchain's compiler through Lake on the unchanged file, then on a
copy with extra inspection commands before the namespace closed.
Both generated fresh object files in separate log directories and
exited successfully without warnings. No library installation was needed.

The earlier record had 21 print commands. There are **23 public
theorems**, two private theorem helpers and three noncomputable real
definitions. The original print list omitted vVal_identities and
ppmm_negP0_sub_4bp3_pos. The latter was mentioned in the old inventory
as a dependency. The copy explicitly queries all seven extra declarations.
All 28 report only the following standard foundational axioms.

- **propext** identifies logically equivalent propositions.
- **Quot.sound** identifies quotient representatives related by the
  defining relation.
- **Classical.choice** allows nonconstructive selection. It occurs in
  the transitive dependencies, including the real-number definitions.
  This audit makes no claim of executable algorithms extracted from them.

No unfinished goals, placeholder axioms or additional axioms were found.
The [receipt](../certificates/milestone-9-1-lean-v2.json) records signatures,
line numbers, dependencies from elaborated types and proof bodies among
the named local declarations, and the complete axiom output. There are
17 direct edges. For example the mixed-bias result uses six local helpers.
The graph excludes imported library internals and unnamed compiler details.
A missing local edge can mean a proof repeats a derivation.

## 2. Declaration-by-declaration correspondence

The exact hypotheses and conclusions are preserved in the receipt.
The table states what each proof contributes and where a model-level
argument must connect it. All rows have **verified Lean statements**.
Application to the original objective is **unverified in Lean**.
Numbers in the second column identify possible reuse, without requiring
a particular proof strategy.

Use $q=1-S$, $\mu=q/2$, $v=q/3-\mu^2$. Write $a$ for the signal
(ap or α), $t>0$ for the interference magnitude (bm or β), $b$ for
bias and $F$ for its unweighted loss. In the negative-bias formulas
$n=-b$ is bn. In the mixed positive-bias formulas $s=a+b$, $x=a/s$,
$P_0=a^3+4a^2b+6ab^2-3a^2-8ab-6b^2$ and $D=x^2-3x+3$.
Except where stated the model uses $0<S<1$. The four signs follow the
physical corner order in master §2, with minus written as m and plus as p.

| Lean declaration | Reuse | Verified statement and missing connection |
|---|---|---|
| qVal | 9.2 | Defines $1-S$ on all reals. Show it is the continuous mass. |
| muVal | 9.3 | Defines $q/2$. Prove expectation against the mixed law. |
| vVal | 9.3 | Defines $q/3-\mu^2$. Prove the second moment and variance. |
| vVal_identities | 9.3 | Two algebraic factorizations of $v$ for arbitrary real $S$. |
| vVal_bounds | 9.6 | Proves $0<v<q/3$ on the open domain. Apply after deriving the integrated error. |
| coercivity_edge_bound | 9.5 | For $a>1$, $0\le x_0\le1$, bounds the sum of two cubics below by $(a-1)^2/[3(a+1)^2]$. Recover the lost factor $q$ when integrating. Global coercivity is false. |
| quad_linear_lower_bound | 9.10 | For $0<I\le1$ and $a,c\ge0$, the affine quadratic with cross coefficient $1+I$ is at least $I$. Center the biases first. The tail argument with coefficient $2I$ requires its own inequality. |
| bias_pos_deriv_ppmm | 9.11 | At $0<a\le1,t>0$ a polynomial is positive. In mixed it equals $-3tF_b(0)$. Check $t\ge a$ for that chart. |
| bias_pos_deriv_ppmp | 9.11 | For $0<t\le a\le1$, the expression $F_b(0)/q$ in common is negative. Zero-bias tests alone cannot exclude all negative biases. |
| stop_loss_core | 9.10 | For $0\le w\le q$ compares two cubic expressions strictly. Derive the expectation comparison and the remaining Peano terms separately. |
| exact_witness_half | 9.18 | A fixed rational expression equals $-4741/30720000<0$. Prove the loss identity at the physical trial and distinguish this from optimality. |
| mpmm_stationarity_window | 9.11 | For $a,t,w>0$ the polynomial stationarity hypothesis gives $2a<(a+1)w<3a$. Derive it for $w=a-n$. |
| mpmm_alpha_gt_one | 9.11 | $a>0$, $w<a$ and the strict lower window imply $a>1$. The seam $w=a$ needs separate treatment. |
| mpmm_deriv_signs | 9.11 | Given $a>1$, $w>0$ and the strict upper window, proves two positive expressions. Identify them with scaled derivatives after stationary substitution. |
| mpmp_den_gt_two_f1 | 9.11 | For $t>0,n,k\ge0$ proves the denominator polynomial exceeds $2f_1$. Positivity still needs $f_1>0$. |
| mpmp_f1_le_zero_numS_neg | 9.11 | If $t>0,k\ge0,t+k<2,f_1\le0$, the numerator is negative. No hypothesis $n\ge0$ is needed here. |
| mpmp_signs_pos | 9.11 | With $t>0,n,k\ge0$ and the stationary polynomial equation, proves two positive and three negative factors. Use $a=t+n+k$ and recover the derivative multipliers. |
| ppmm_q_le_zero_s_le_smax | 9.11 | $0\le x\le1,s>0,Q_{\rm mm}\le0$ gives $Ds\le3-x$ and five auxiliary bounds. Show the chart satisfies the premise. |
| ppmm_neg_P0_pos | 9.11 | $0\le x\le1,s>0,Ds\le3-x$ implies $-P_0>0$. Needed for division. |
| ppmm_bernstein_quad_pos | 9.11 | A particular quadratic in $s$ is positive for $0\le x\le1,Ds\le3-x$, even without a positive lower bound on $s$. This is a fixed polynomial proof. |
| ppmm_negP0_sub_4bp3_pos | 9.11 | Under $x\le1,s>0,Ds\le3-x$, proves $-P_0-4b^3>0$. No lower bound on $x$ is assumed. |
| ppmm_hid_ab | 9.11 | Private polynomial identity in $a,b,t,P_0$ under the defining equation for $P_0$. Used internally. |
| ppmm_hid_xs | 9.11 | Private identity factoring the substituted degree-eight polynomial as $2s^6(1-x)$ times the displayed quadratic. Used internally. |
| ppmm_bm_limit_pos | 9.11 | For $0\le x\le1,s>0,Ds\le3-x$ proves $-P_0+2(a-1)b^2>0$. No limit theorem is encoded. |
| ppmm_df_dbp_pos_on_dF_dbm_le_zero | 9.11 | For $0<x<1$, $0<s\le t$, $Ds\le3-x$, $0\le q\le1$ and $q(-P_0)\le4b^3$, proves the polynomial for $tF_b$ positive. Prove the reductions from the derivative hypothesis before using it. |
| ppmp_ap_ge1_offshell | 9.11 | For $0\le S\le1$, $a\ge1$, $0<u<\min(t,a)$ proves a numerator positive. The derivative multiplier needs $q>0$. The shift convention below matters. |
| ppmm_gap_lower_bound | 9.11 | For $0<q<1$, $0<a\le u\le t\le(1-a+t)q/2$, the displayed difference exceeds $u^2/6$. Identify the centered affine comparator. |
| l5c_mpmp_ap_le1_mono | 9.10 | For $0<t\le m\le a\le1$ proves the numerator of the positive-interference $m$ derivative positive. Link $b=-m$ and the factor $q/(3a^2)$. |

**Two points to preserve when porting.** For the common chamber let
$u=t-b$. With derivatives at fixed physical bias, the polynomial in
ppmp_ap_ge1_offshell is $12a^2t^2(F_t+\mu F_b)/q$.
Equivalently the combination is $F_t-\mu\,\partial_u F(a,-t,t-u)$
when $F_t$ still denotes the fixed-bias derivative. Taking both
derivatives in the transformed coordinates changes this formula.
For the two-corner negative-bias chamber the radial derivative after
stationarity contains the additional factor $a-1$. Prove its sign
before concluding strict positivity. With $a=t+n+k$ and
$f_1=(a+1)(t+k)-2a>0$, we have $0<f_1\le a(a-1)$.

The [external comparison](../experiments/check_m9_1_links.py) reads
selected expressions from the Lean headers and compares them exactly
with the chamber extensions. It also evaluates the original mixture
loss at $(S,I,\lambda)=(1/2,1,1/100)$ for
$(1,-1/10,1/40,109/400)$. Its difference from $5/48$ agrees with
the [perturbation calculation](../experiments/exact_axis_certificate.py).
These symbolic and rational comparisons test the interpretation.
Only the statements in the Lean source have been checked by the kernel.

## 3. Formalisation gap register

The source is the [archived question](../PROBLEM.md) with the
[master theorem](../results/milestone-8-10-master-theorem.md) as target.
All work packages below are **unverified in Lean**. The machine-readable
graph in the receipt preserves the [earlier register](../results/milestone-8-2-theorem-register.md)
dependencies separately from the planned proof order. It supplements
them with the strengthened results of 8.6–8.10. Rows identify direct
prerequisites for the planned route. The number order need not be the
implementation order.

| Step | Direct prerequisites | Required proof or deliverable |
|---|---|---|
| 9.2 | 9.1 | Pin the project and specify the unrestricted four-real domain, positive penalty, independent mixed law, objective, sign orbits, axes, cuts and target statements. Define propositions without assuming their proofs. |
| 9.3 | 9.2 | Prove the probability and integration facts, integrability, independence, atom and edge contributions, moments and conditioning. |
| 9.4 | 9.3 | Derive scalar loss, both symmetries, normalized penalty and value, and the two-way off-axis coordinate map. |
| 9.5 | 9.4 | Integrate and optimize the scalar branches, including zero signal, strictness and all equality cases. |
| 9.6 | 9.5 | Compute the exact axes with unique dropped bias, prove continuity and compactness of the relevant sublevel and attainment. Disprove global coercivity separately. This closes Task 1. |
| 9.7 | 9.4 | Establish the truncated-power moment, derivative cross moment and 12 closed scalar extensions with every seam. |
| 9.8 | 9.7 | Prove differentiability, positive clearing factors and coverage by the 72 stationary systems, including simultaneous zero corners. |
| 9.9 | 9.2 | Prove soundness of any certificate languages used for exact signs, covers, contraction and uniqueness. Replace certificates with direct formal proofs where feasible. |
| 9.10 | 9.6 9.8 9.9 | Prove sign exclusion for both importance orders using the corrected T38 barrier, comparisons and exact remaining covers. |
| 9.11 | 9.10 | Prove monotonicity at live optimal biases, strict bias positivity, equality restrictions, ordering and six charts with canonical seams. |
| 9.12 | 9.6 9.8 | Select the least value and recover exactly the winning set, including ties and axes. Prove the sign-orbit bijection. The faster inverse route also uses 9.11 and 9.17. Finite cardinality uses 9.13. |
| 9.13 | 9.11 9.12 | Prove winning-level relaxation, complex projection and fixed-ratio finiteness, all nine escape exclusions from v2 and complex isolation even for singular roots. |
| 9.14 | 9.13 | Supply an isolated-root affine Bézout theorem, verify cleared degrees and lift counts, deduce 640 off-axis orbits and 1,284 physical tuples. |
| 9.15 | 9.6 9.12 | Prove the cut predicate including zero, scaling, quotient characterization, participation, strict upper bound, limiting-axis estimate and coexistence. |
| 9.16 | 9.14 9.15 | Define complete label lists, relative boundaries and physical incidence. Verify all one-sided event tests, ties, interfaces, persistent events and multiplicities. |
| 9.17 | 9.2 | Prove the general algebraic engine, including degree drops, gcd pivots, lifting, sign invariance, quantifiers, termination and algebraic encodings. Specialize to the graphs of 9.12, 9.15 and 9.16 in 9.19. |
| 9.18 | 9.9 9.14 9.15 9.16 9.17 | Formalise the five fixed cases, equal-importance regimes, exceptional and reciprocal rays, exchanges, activation, singularity and the strict improved trial bound. Include global comparisons for all optimality claims. |
| 9.19 | 9.16 9.17 | Combine Tasks 1–3 and conclusions I–IV over all admissible reals. Prove the finite exact procedure on algebraic inputs and the inverse implementation equivalence wherever relied upon. |
| 9.20 | 9.18 9.19 | Check the full closure of the main theorem and examples, clean builds, axioms, assumption parity and source fidelity. Only then assess end-to-end verification. |

**Critical separation.** Value selection and physical recovery do not
depend on complex isolation. Prove them via the original 72 systems
before optimizing the representation. The threshold argument can
proceed without Bézout. Examples test the general theory and cannot
serve as evidence for a universal quantifier. The availability of
suitable Mathlib implementations of the isolated-root theorem and
the decision engine has not been established here. No imported paper
theorem may enter the Lean proof as an unchecked axiom.

## 4. Reproduce and continue

From the problem directory in the existing repository environment,
run the following in PowerShell. Use the log directory printed by the
first command for the second. The second command compares against
the saved audit receipt. A replay never updates that receipt.

~~~powershell
$py = (Resolve-Path ../../.venv/Scripts/python.exe).Path
$run = & $py -B -X utf8 experiments/run_m9_1_lean.py
if ($LASTEXITCODE -ne 0) { throw $run }
$logs = "experiments/output/m91-check-" + [guid]::NewGuid().ToString("N")
& $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B -X utf8 experiments/check_m9_1_baseline.py --run-dir $run[0]
if ($LASTEXITCODE -ne 0) { throw $logs }
~~~

The [runner](../experiments/run_m9_1_lean.py) stores both compiler streams, actual compiler PID, CPU,
memory, time, output objects and exit statuses under a fresh ignored
directory. The audit uses Python 3.13.4 and SymPy 1.14.0 with exact
arithmetic. No random inputs or numerical tolerances are involved.
The [checker](../experiments/check_m9_1_baseline.py) tests the report's
references as well as the transcripts. Receipt v2 supersedes the draft
v1 after correction of the path to the earlier register. The Lean builds
and axiom results are unchanged.
Future source changes should use a new versioned record. The next
target is a faithful formal specification in 9.2. Release work stays
in Milestone 10.
