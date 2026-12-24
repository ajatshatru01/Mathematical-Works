# Independent reconciliation of established model cases

Status: **verified at the correspondence scope below**, 2026-12-07.
This closes the reconciliation of established case families with the audited
exact representation. It does not claim execution of the unrestricted selector
on every case, a fresh replay of every historical exclusion, or completion of
the final independent release audit.

## Claim and dependencies

For the five independently certified fixed global cases, the independently
specified winning roots represent the same physical stationary configurations
and objective values as the inverse stationary equations. For the established
ray and region families, the representation, physical labels, multiplicities
and duality conventions agree with their certified selection rules. Global
exhaustiveness is inherited from those established proofs and the assembled
completeness audit, not inferred from sampled points or matching decimals.

| Established case | Reconciliation evidence | Global comparison source |
| --- | --- | --- |
| S=1/5, I=1, penalty=1/200 | Fresh independent physical root replay; inverse root reconstruction strictly inside its unique isolating box; common/affine; four configurations | Hash-checked independent fixed-case bundle and replay |
| S=1/3, I=1, penalty=3987/1000000 | Same exact root identification; common/common; four configurations | Hash-checked independent fixed-case bundle and replay |
| S=4/5, I=5, penalty=1/100 | Same exact root identification; feature 2 stronger; mixed/common; two configurations | Hash-checked independent fixed-case bundle and replay |
| S=1/2, I=1, penalty=1/100 | Scale, penalty and original objective agree modulo the independent isolated degree-seven root; two configurations | Full-network fixed-case replay, not the historically restricted symmetric certificate alone |
| S=3/5, I=1, disappearance coexistence | Exact algebraic root transport and equality to the axis value; six configurations | Independent global coexistence replay, including the recent broader validation |
| Complete equal-importance diagram | Parameter-symbolic symmetric-family identity; asymmetric charts covered by the earlier original-objective correspondence; feature-swap counts reconciled below | Established complete equal-importance proof; no new projection of its phase boundaries |
| S=3/5, I=9/10 complete ray and dual | Whole-ray recovery uses the same physical chart; generic point and dual have identical monic root equations and isolating boxes, equal scale, correct value rescaling and feature labels | Accepted 27-panel whole-ray proof; independent generic point exclusions |
| S=3/10, I=99999/100000 complete ray and dual | Prior exact T/A/C root replay and ordered output; three independent point comparisons; fresh global exchange and activation reports have matching physical labels and counts | Established interval exclusions and the separately recomputed global event exclusions |
| Participating sparse region and dual | All-rays proof provenance checked; actual sparse point/dual root, physical objective and count comparisons retained | Established all-rays sparse theorem |
| Axis-only rays and exceptional input geometry | Audited assembled axis ray; repeated/singular parameter roots and fiber/event controls retained | Completeness audit and pinned unified validation records |

The full-ray rows combine a proved representation correspondence with existing
independent certificates. They are not independent unrestricted whole-ray
selector runs. Three low-ray point comparisons alone do not establish a ray.

## Exact identification and boundaries

The three fresh physical-root checks derive derivatives from the original
truncated-power objective. Exact contraction verifies a root of the inverse
equations; its reconstructed physical box lies strictly inside the independent
unique-root box. This establishes identity, rather than numerical proximity.
The two symmetric checks reduce rational expressions in the quotient ring of
the independent root polynomial, checking every denominator is invertible.
Their root intervals contain exactly one positive root. The inherited source
proof supplies chamber feasibility and global exclusion.

For the symmetric family, independently extract A and B from the original
objective, J=2q/3-4rB+2r^2(A+penalty). The checked identities are
r=2B_H/A_H, penalty=B/r-A and value=2q/3-2rB. Substitution
d=1, f=g=H, relative importance=1 into the inverse equations gives these
identities for symbolic S and H wherever the denominators are defined. The
established symmetric-family theorem supplies their positivity on the winning
branch. This identity is not a new proof of global branch selection.

At equal importance an asymmetric feature-swap family consists of **two**
simultaneous-sign orbits and therefore four configurations. A symmetric family
has one such orbit and two configurations: feature swap is already simultaneous
sign reversal. The two axes contribute four configurations. Thus all counts
in the complete diagram follow from

    2 * symmetric families + 4 * asymmetric swap families + 4 * axis families.

This gives 2, 4, 6, 8 and 10 as appropriate, including the ten-configuration
triple coexistence. The historic six-configuration coexistence report's
`minimizer_orbits: 2` counts families; it means three simultaneous-sign orbits.
No continuous minimizing family is asserted by these finite examples.

The low-ray activation interface has one physical owner and two configurations;
it is not two competing orbits. Its exchange has two orbits and four
configurations. At its continuous disappearance only the two axes remain.
These distinctions agree with the independently certified event reports and
the canonical boundary convention in the completeness audit.

## Reproducible evidence and negative controls

New checkers and reports:

- `experiments/reconcile_independent_fixed_roots.py` and
  `certificates/independent-fixed-root-reconciliation-v1.json`: three roots,
  completed in 14.1 seconds.
- `experiments/reconcile_symmetric_cases.py` and
  `certificates/symmetric-case-reconciliation-v1.json`: universal identity and
  two exact root transports, completed in 8.2 seconds.
- `experiments/reconcile_established_cases.py` and
  `certificates/established-case-reconciliation-v1.json`: provenance and
  cross-case consolidation, completed in 8.7 seconds.

Each script rejects optimized Python execution and requires a fresh output
path. Successful source fingerprints are preserved. Durable process logs are
under `experiments/output/independent-fixed-root-reconciliation-v2/`,
`symmetric-case-reconciliation-v2/` and `established-case-reconciliation-v2/`.
They include exit status, stages, elapsed/CPU time and resource sampling.
Failed initial runs are retained. The consolidation failure was a wrong source
filename: the anchor certificate pins `certified_point.py`, not its V2 successor.
The correct frozen source matches without modifying either source or certificate.

Wrong penalties and values are rejected by exact nonzero residuals. Omitting
dual value rescaling is rejected symbolically. The multiplicity check rejects
counting an asymmetric swap family as a single sign orbit. Pinned earlier
checks reject missing cover regions, false Bernstein signs, displaced roots,
double-counted interfaces, reversed event order and false uniform bands.
Hash verification preserves their provenance; it is not a fresh replay.

## Remaining separate obligations

The deferred unrestricted anchor-ray comparison remains in Milestone 7.
Final master-theorem assembly, reconciliation of historical status entries and
replay from the final research export remain separate work. General singular
event support has an audited exact specification and focused controls; the
case reconciliation does not demonstrate practical execution on every possible
exceptional model fiber. Milestone 6 is not declared complete by this record.
