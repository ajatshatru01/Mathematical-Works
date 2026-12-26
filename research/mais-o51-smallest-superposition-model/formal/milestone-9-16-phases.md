# Milestone 9.16 — Physical phases and events

**Claim.** At every admissible parameter triple, a complete phase
exists. Every such phase counts all off-axis sign orbits with multiplicity.
The physical closure, incidence and one-sided tests agree with the
definitions in [the master theorem §5](../results/milestone-8-10-master-theorem.md)
and [the event audit §4](../results/milestone-8-6-disappearance-audit.md).
See [Phases](MaisO51/Phases.lean) for the predicates,
[Exact](MaisO51/Exact.lean) for the output contracts, and
[Targets](MaisO51/Targets.lean) for the formal statement.

## Complete patterns

[PhaseLists](MaisO51/PhaseLists.lean) uses the finiteness and uniform
bound from [9.14](milestone-9-14-count.md). The domain is 0 < S < 1,
I > 0 and λ > 0. The winner is a global minimizer in the original
four real coordinates. The positive first weight selects one member
of each non-axis simultaneous-sign orbit. Features keep their original
order, even at I = 1.

* `phase_exists` lists the finite representative set. `phase_indexed`
  gives the converse test for an arbitrary proposed list. The index
  map is injective into physical tuples, has exactly the representative
  set as image and realizes the specified label at each position.
* `phase_empty` handles zero positions. `phase_length` and `phase_bound`
  identify the length with the orbit count n ≤ 640. `phase_complete`
  compares any two enumerations by permutation. `phase_multiplicity`
  counts the representatives passing any Boolean label test, allowing
  repeated labels without identifying their physical graphs.
* `axis_flags` identifies the two axis bits with m = A together with
  I ≤ 1 or I ≥ 1 respectively, where m is the actual minimum and
  A is the axis value. `nonaxis_count` means n ≥ 2.
  `coexistence_count` means m = A and n ≥ 1. `orbit_count` is their
  union with the two-axis case m = A and I = 1, using the bijective
  signed orbit description. A sign reversal alone contributes no tie.
* For all eight corners, `label_zero` preserves zero separately and
  assigns it to the active side. `sign_scale` allows any positive
  clearing factor. `order_label` uses w₁² > 0 off axis to identify the
  magnitude comparison with the cleared difference w₁⁴ − (w₁w₂)².

## Closures and incidence

[PhysicalLimits](MaisO51/PhysicalLimits.lean) compares each Euclidean
squared-distance test with the product metric on real coordinates.
A Euclidean ball of radius ε lies inside the product ball of radius ε.
The product ball of radius ε/2 suffices in the other direction for
three or four coordinates. Both statements use strict inequalities.

* `approaches_closure` restricts witnesses to admissible parameters.
  `relative_boundary` also restricts the center and intersects the two
  closures for P and its complement within the domain. The proof
  applies to any predicate, including every phase or event.
  `boundary_approach` supplies distinct nearby witnesses on both sides.
* `incidence_closure` takes closure of the joint graph of admissible
  parameters satisfying P and all their winning quadruples. It uses
  the same radius for both blocks. `incident_at_zero` allows an ambient
  center at zero penalty. Every witness still has positive penalty.
  No ratio or division is used to encode an axis tuple.
* `side_sequence` uses 1/(n+1) for the forward direction and simultaneous
  eventual distance bounds for the reverse direction. Every term has a
  positive penalty on the requested strict side, the same S and I, a
  winning representative and the required test on that very tuple.
  The sequence need not be monotone. `side_sign` passes the two
  canonical signs to weak inequalities by continuity of the corner.

## Event classification

[PhaseEvents](MaisO51/PhaseEvents.lean) proves `event_test` for every
event, given a complete phase, actual minimum and cut. These data exist
by `phase_exists`, `minimum_value_unique` and
[9.15](milestone-9-15-disappearance.md). The conditions can overlap.

| Event | Exact test |
|---|---|
| Orbit tie | n ≥ 2, or n ≥ 1 and m = A, or m = A and I = 1 |
| Non-axis tie | n ≥ 2 |
| Coexistence | m = A and n ≥ 1 |
| Interface | A recorded corner has exact zero code |
| Activation | Opposite canonical bits along the two sides at one common representative and corner |
| Exchange | Distinct representatives with left-only and right-only incidence respectively |
| Disappearance | λ equals the unique cut, hence a zero cut cannot fire on the positive ray |

`activation_interface` proves the zero-corner implication. The test
still requires the side witnesses. `exchange_tie` requires two distinct
off-axis representatives. `persistent_axes` proves an actual persistent
tie on the entire equal-importance ray above its cut. Neither exchange
nor activation nor a non-axis tie occurs there.

For any row satisfying `SectorCorrect`, `sector_persistence` retains
one flag for each event over every point in its sector. The list
position comes from the fixed event enumeration. `sector_fibres`
recovers a duplicate-free exhaustive list of physical winners at
each penalty, in branch order, with all encoded labels and length
2(n + AxisCount). A boundary or a change in counts does not require
an activation or exchange flag. The proof assumes no particular
partition and does not infer an event from a projection cut.

`phase_target` proves the phase clause of `DiagramTarget`.
`diagram_remaining` isolates the four outstanding requirements
`GraphDescription`, `CodeAdequacy`, `PointProcedure` and `RayProcedure`.
Construction of verified algebraic procedures and verification of
the full master theorem remain open.

## Verification and replay

**Verified** with Lean 4.19.0, warnings treated as errors. The three
modules contain 37 theorems and 42 audited declarations. The audit
permits only propositional extensionality, quotient soundness and
classical choice. Classical reasoning is used for finite enumerations
and witness sequences. These are mathematical existence proofs.
The [checker](../experiments/check_m9_16_phases.py) tests 30 removed
clauses, five false substitutions, a forbidden proof, an unauthorized
axiom and three incomplete reports. It checks the audited 9.15 prefix,
compiler records, source hashes and axiom inventories against the
[receipt](../certificates/milestone-9-16-phases-v1.json).
No random trials or numerical tolerances are involved.

Run the [9.15 sequence](milestone-9-15-disappearance.md) in the
problem directory, then use the [driver](../experiments/run_m9_16_lean.py)
in the same PowerShell session.

```powershell
$stages += @('--disappearance',$disappearanceRun)
$phaseRun = Invoke-IsolationStage run_m9_16_lean $stages
& $py -B -X utf8 experiments/check_m9_16_phases.py @stages --run-dir $phaseRun
if ($LASTEXITCODE) { throw "Phase audit failed" }
```
