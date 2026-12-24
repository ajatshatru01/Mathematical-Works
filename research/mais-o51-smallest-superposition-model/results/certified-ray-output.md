# Exact complete-ray output and event selection

Date: 2026-12-06. Status: **verified output assembly and validation using
established global certificates**. This is a concrete complete-ray output
for one established ray and its dual, not unrestricted selection over new
parameters and not an independent replay of all global exclusions.

The record `certificates/certified-low-ray-output-v2.json` describes every
positive penalty at `S=3/10, I=99999/100000`. It preserves the inherited
proof dependencies and provides polynomial root definitions, isolating
boxes, physical weight/bias reconstruction, loss formulas and ordered
phase cells. Event polynomials are stored as exact coefficient/monomial
lists, avoiding the parser limits of very large expanded expression strings.

## Ordered cells

| Penalty | Global winner | Configurations |
|---|---|---:|
| `0<lambda<T` | High-ratio common/common orbit | 2 |
| `lambda=T` | High- and low-ratio common/common orbits | 4 |
| `T<lambda<A` | Low-ratio common/common orbit | 2 |
| `lambda=A` | Same continued orbit, assigned to common/affine | 2 |
| `A<lambda<C` | Common/affine orbit | 2 |
| `lambda=C` | Feature-1 axes; continuous disappearance | 2 |
| `lambda>C` | Feature-1 axes | 2 |

Here `T,A,C` are exact selected coordinates of unique simultaneous
polynomial roots. Their rational isolators prove `0<T<A<C`. Approximate
values are respectively `.0006049229473`, `.0020732498854`, and
`.0126023301858`; those decimals do not define the events.

All non-axis winners have opposite weight signs and positive biases. The
record retains one sign representative and explicitly includes simultaneous
weight reversal. Common-branch selection uses the appropriate certified
panel and branch index, with the activation-band selector closing the last
interval. Affine selection uses the certified unique continuation in
`0<d<=11/20, 0<f<1` with its weak-corner feasibility condition. At the
interface the common endpoint is not counted as another orbit. At `C` the
limiting affine shape is not counted as a positive-interference minimizer.

For the dual, the physical importance is `100000/99999`, penalty and
objective are multiplied by `100000/99999`, and physical features are
swapped. Root equations stay in the original normalized coordinates;
the record explicitly stores the transformation. Applying this transformation
twice recovers the entire original record exactly.

## What was checked afresh

The assembler rebuilds all three event systems from the model's moment
polynomials and affine continuation, performs exact contractions in the
stored rational cubes, and rejects displaced roots. It checks the dependency
hashes, all 56 panel joins, the activation-band join, upper-ray/threshold
join, strict event ordering and orbit counts. This assembly completed in
12.2 seconds in the recorded environment.

`experiments/check_certified_low_ray_output.py` separately loads and
recontracts the serialized event systems, validates the seven output cells,
and compares classifications at `lambda=1/2000,1/1000,1/250` against the
three fresh generic point certificates. It checks feature-swap reconstruction
and penalty scaling. Five negative controls reject a doubled interface
count, a missing penalty panel, reversed event order, a displaced serialized
event root, and treating a rational center as the exact event. The check
completed in 8.2 seconds. Evidence is
`certificates/certified-low-ray-output-check-v1.json`.

These tests establish output correspondence to the accepted proof. Hash
checks protect provenance but do not replace an independent mathematical
replay of the source exclusions. The fresh point comparisons are checks at
three points, not an independent full-ray comparison.

## Executable queries

From the repository root, this selects every minimizer at the exact exchange:

```
.venv/Scripts/python.exe -X int_max_str_digits=0 research/mais-o51-smallest-superposition-model/solver/select_certified_ray.py T --input research/mais-o51-smallest-superposition-model/certificates/certified-low-ray-output-v2.json --report research/mais-o51-smallest-superposition-model/certificates/low-ray-exact-T-query.json
```

Use `A` or `C` for the exact activation/disappearance event, a rational such
as `1/1000` for an ordinary point, and `--dual` for the swapped physical ray.
Output paths must be fresh. Returned recipes include exact selected-root
objects, coordinate mappings, weights, biases, objective expressions and
the complete configuration count.

The fast rational query uses exact comparisons with the event isolators.
If a rational lies inside one of those tiny isolators, it explicitly requests
further algebraic comparison; it does not guess which side wins or equate
the rational with the event. The full ray record remains an exact symbolic
classification there, but connecting that last comparison to the general
algebraic input backend is still an integration obligation.

## Remaining Milestone 6 work

This closes a concrete output-format and known-ray integration step.
Remaining: a uniform event/input interface beyond this certified ray,
fresh exhaustive event selection without inheriting a known global answer,
end-to-end exceptional parameter validation, and consolidation of the
model-wide completeness theorem with its audited dependencies. The deferred
unrestricted anchor projection benchmark is not reinstated as a prerequisite.
