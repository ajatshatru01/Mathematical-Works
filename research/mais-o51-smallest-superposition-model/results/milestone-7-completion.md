# Milestone 7 completion and register addendum

**Milestone 7 complete** under the revised exact-algorithmic criterion, 2026-12-24.
This verified synthesis applies to 0 < S < 1, I > 0 and positive penalty.
Counts include simultaneous sign reversal.

## Current theorem register and open obligations

This entry supersedes the milestone status in [THEOREMS.md](../THEOREMS.md),
[OPEN_PROBLEMS.md](../OPEN_PROBLEMS.md), [PLAN.md](../PLAN.md) and the
[Milestone 6 reconciliation](milestone-6-completion-reconciliation.md).
The audit pins their original bytes.

| Obligation | Disposition and evidence |
|---|---|
| All winners, values and transitions | Verified at the [algorithmic theorem's scope](final-classification-theorem.md). Rational and real-algebraic inputs admit finite exact selection. Arbitrary real inputs have a semialgebraic characterization. Full fibers on intervals and at events determine labels, multiplicities, ties and disappearance. |
| Continuous minimizing families | [Analytically excluded](finite-minimizing-fibers.md). Isolation and degree checks give a coarse upper bound of 9,184 configurations. |
| Singular winners | Verified exclusions for [unequal magnitudes in both strict interiors](intermediate-singularity-bands.md), [equal magnitudes](symmetric-singularity-exclusion.md) and [affine-weak including its activation seam](affine-singularity-exclusion-complete.md). The [mixed/common seam example](singular-interface-winner.md) at S=4/5 has nullity one and exactly two configurations. |
| Exceptions | The [stationary mergers](stationary-branch-mergers.md) lose to an axis. The [sparse exchange](milestone-4-sparse-exchange.md) meets disappearance. The [exception audit](milestone-7-exceptional-case-audit.md) distinguishes model behavior from synthetic tests. No geometric census of every exceptional locus is asserted. |
| Independent comparisons | The [export replay](milestone-7-export-audit.md) verified the 27-panel anchor proof, the 56 lower panels of the low ray, its upper continuation and disappearance. Fresh unified comparisons give four configurations at exchange and two at activation. The five fixed global cases, half-slice and exceptional inputs were checked separately. |
| Coverage and adverse tests | The [receipt](../certificates/milestone-7-export-audit-v1.json) records 109 successful distinct jobs and 16 failed attempts resolved by subsequent runs. The two final coverage lists are empty. The audit checked inequalities separately from interval coverage. All 860 archive files passed extraction checks. Four selected checks passed again from the extracted copy. |

## Optional engineering validation

The unrestricted general-selector comparison on (3/5,9/10) is **optional and unrun**.
The independent ray proof determines the winners there. General correctness
relies on exhaustive candidate representation, exact value comparisons and
finite fiber and event selection. No proof step requires an observed runtime
on this ray. Practical unrestricted whole-ray performance and agreement of
that specific implementation run remain unverified.

## Reproduction and handoff

Follow the [audit instructions](milestone-7-export-audit.md#replay) for the frozen
proof inputs. Run `python -B -X int_max_str_digits=0 experiments/check_m7_completion.py`
from the problem directory to verify the [completion record](../certificates/milestone-7-completion-v1.json)
and audit receipt. The original ZIP predates this addendum.

**Milestone 8 remains open** for the final master theorem, term-by-term
reconciliation with the original objective and release review. The audit
reuses project libraries. External peer review, formal verification and
novelty are outside its scope.
