# Unified exact inputs and validation

Status: **verified for the cases explicitly listed below**. This record does
not assert completed model-wide validation or Milestone 6 completion.

## Input and output contract

`solver/mais_classify.py` accepts three modes. `point S I penalty` accepts
rationals and real-algebraic root-index inputs supported by the point selector.
`root S I --input FILE` accepts a finite list of sparse rational polynomial
equations, a rational closed box and a selected coordinate. It uses exact
fiber geometry to require exactly one simultaneous real tuple in that box.
Repeated roots and singular isolated tuples are allowed; empty, ambiguous
and positive-dimensional parameter specifications are rejected. This
uniqueness requirement is stronger than uniqueness of the selected coordinate
alone and is intentional. `event --input FILE` accepts the rational tie or
interface proposals of the fresh event checker.

All modes require fresh `--report FILE` and `--checkpoint FILE` destinations.
An event proposal is not an accepted global certificate: event mode recomputes
root contraction, chart feasibility and all six global competitor exclusions.
The report retains that proof and a sparse joint-root representation. Every
squared weight, bias and minimum value is a rational function of that root.
Taking positive square roots with the reported signs, and then simultaneously
reversing both signs, recovers each physical orbit. An activation interface
has a single canonical affine owner; it is not counted twice.

The event fast path requires rational S and I and the isolated nonsingular
event hypotheses checked by `certified_event_v2.py`. Singular parameter-root
support does not imply that this contraction checker can certify singular
stationary events. Root mode can invoke the general point backend, whose
theoretical termination does not imply a practical runtime bound.

For positive penalty, the explicit participation lower bound supplies an
additional exact axis shortcut, including its feature-swapped counterpart.
It is a sufficient axis region, not a formula for the exact participation
cutoff. Its source is `milestone-5-unequal-participation.md`.

## Demonstrated operation

* `unified-low-exchange-v1.json`: fresh global unequal-importance tie, two
  distinct orbits and four signed configurations.
* `unified-activation-v1.json`: fresh global activation interface, one physical
  orbit and two signed configurations.
* `unified-exception-inputs-v1.json`: repeated rational and algebraic roots;
  singular isolated tuple; rejection of empty, ambiguous and nonisolated
  parameter inputs; exact equal-importance axes; algebraic sparsity and
  importance; participation-bound axes and their dual; a sparse axis example;
  invalid parameter-domain rejection. Synthetic positive-dimensional
  minimizing-fiber geometry retains a continuum. This is not evidence that
  a continuum occurs in this model.
* `unified-event-reconstruction-v1.json`: the two event reports independently
  reproduce the original truncated-power chamber objective at their rational
  centers. Eight corrupted outputs are rejected (signs, count, penalty
  coordinate and objective). This checks output correspondence. It is not a
  substitute for the exact root proof, nor a claim of feasibility at a center
  infinitesimally across a chamber seam. At a tie, equality is imposed at the
  joint root, not asserted at its rational center.
* `coexistence-broader-validation-v1.json`: fresh independent global-cover
  replay at S=3/5, I=1 and the exact symmetric disappearance tie. It verifies
  four axis and two non-axis configurations, and rejects invalid bias
  brackets and missing cover regions. The replay completed in 239.3 seconds.
  All 26 pinned bundle files and the three pinned package versions match.
  This replays the established coexistence proof; it does not exercise the
  unrestricted inverse selector at that point.

`unified-validation-summary-v1.json` records hashes and successful process
exit statuses for these five validation runs. The historical coexistence
report's `minimizer_orbits: 2` groups the four axes as one family; it must not
be read as a count of simultaneous-sign orbits. Its explicit physical count
is four axes plus one non-axis sign orbit, hence six configurations.

Reports reside in `certificates/`; their instrumented logs reside in
`experiments/output/` under the same stem. `completion.json` records exit
status, `events.jsonl` records stages, and `stats.jsonl` records independently
sampled interpreter CPU and memory. Sources hashed by successful reports
must remain unchanged or their reports must be regenerated.

## Outstanding coverage

These checks do not demonstrate the unrestricted inverse backend on every
exceptional model fiber. In particular, general singular transition events,
the equal-importance non-axis selector, the participating sparse branch,
and arbitrary-ray transition extraction still need end-to-end reconciliation.
Update: `participating-sparse-output-v1.json` now closes the participating
sparse point/dual integration check. Self-contained general ray and event
paths and focused exceptional-fiber/closure checks are documented in
`exact-classification-procedure.md`; their full-model unrestricted execution
is still distinguished from these component tests.
The known complete low-ray output and the exact graph construction are
separate evidence, with their previously documented scope. An independent
coexistence cover replay strengthens validation of that boundary but alone
does not demonstrate the unified inverse selector at coexistence.

No unrestricted anchor projection benchmark was restarted. That deferred
Milestone 7 comparison remains distinct from these local proof obligations.
