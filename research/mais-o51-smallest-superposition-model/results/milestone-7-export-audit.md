# Milestone 7 independent research-export audit

23 December 2026. **Verified computational replay, with the scope below.**
The [receipt and executable schedule](../certificates/milestone-7-export-audit-v1.json)
bind 109 distinct checks to 858 inputs. This note and the receipt bring
the portable export to 860 files. All assertions were enabled.

## What was checked

| Question | Evidence and conclusion |
| --- | --- |
| Are the two strict chambers covered? | All 52 component and partition jobs passed. The independent endpoint sweep verified 1,278 common parents, 177,391 primary leaves and 2,490 refinements of 805 residual parents. The mixed union has 104 tiles and 148,449 leaves. Both final pending lists are empty. The sweep tests coverage. The separate component replays test inequalities. |
| What happens near the axis? | Of 425 affine near-axis boxes, 414 close by the cusp check, two by axis comparison and nine in the sparse chart. Three endpoint cones exclude the remaining separate dense corner. The axis candidate uses the corrected v2 calculation. |
| Can a singular winner exist? | Yes. At S=4/5 the isolated mixed/common seam root has physical nullity one and two sign-related configurations. At positive penalty the strict common/common and strict mixed-weak exclusions cover unequal magnitudes in both orientations. The affine and equal-magnitude checks were replayed separately. Four stationary merger examples lose to an axis. |
| Can a positive-dimensional fiber win? | The [analytic proof](finite-minimizing-fibers.md) excludes this for real 0<S<1 and positive importance and penalty. The symbolic replays check scaling, equations and degrees. The three products are 1,568, 384 and 343 per orientation. Two signs, two orientations and up to four axes give the coarse bound 9,184. |
| Do exact transitions survive fresh global comparison? | On S=3/10, I=99999/100000 the tie has two common/common orbits and four configurations. The activation interface has one orbit and two configurations with the common and affine physical labels. Feature 1 has larger magnitude. The two unified event runs check global competitors afresh. Five additional jobs check the tie, seam, activation band, upper ray and continuous disappearance. All 56 lower panels (24,967 exclusion leaves) were recomputed from the frozen proposal with no resume checkpoint. |
| Are the comparison cases reproduced? | The independent S=3/5, I=9/10 checker replays disappearance and all 27 subthreshold panels with 2,065 exclusion leaves. The dual point comparison uses the reciprocal importance and rescales penalty and loss. The equal half-slice includes 33,100 endpoint leaves and counts 2,6,4,4. The sparse equal-importance exchange and its slope separation were checked. The five fixed global cases give 2,4,4,2,6 configurations in suite order. |
| Are exceptions and errors detected? | The tests include the 72 stationary identities, 80 certificate-rule tests in nine modules, synthetic mergers, nullification, degree drop, root intersections, labels and reconstruction. Controls include incorrect event roots, invalid Bernstein signs, omitted intervals, overlaps, duplicated leaves, false threshold tails and changed multiplicities. Synthetic continua test software behavior only. |

The proof dependencies are the [final strict-chamber join](intermediate-singularity-bands.md),
[transverse regularity](interior-transverse-regularity.md),
[affine exclusion](affine-singularity-exclusion-complete.md),
[equal-magnitude exclusion](symmetric-singularity-exclusion.md),
[singular winner](singular-interface-winner.md) and
[stationary mergers](stationary-branch-mergers.md).
The scope is the positive-penalty problem in [PROBLEM.md](../PROBLEM.md).

## Independence and limits

The proof trees are proposals. The audit reran verification programs in
isolated interpreters with a research-only import path. It also compared
the integer endpoint partition against the prefix-based joins. The
[finite-fiber argument](finite-minimizing-fibers.md) still uses mathematical
reasoning. In particular, the complex projection and large-ratio limits
supply isolation before the degree bound applies. The checks reuse the
project's moment, interval and polynomial routines. This is a reproducibility
audit by the same research workflow, without external peer review or a
formal proof assistant.

Exact replay of the independent anchor theorem does not exercise the full
unrestricted selector on the anchor ray. That performance and comparison
benchmark remains separate. No exhaustive geometric list of singular
seam points, independent rederivation of the entire equal-importance
diagram, publication review or novelty claim follows from this audit.

## Evidence handling

The initial 795-file manifest lacked executable dependencies. Subsequent
snapshots contained 841, 857, 858 and 858 files. The first repairs added
the missing affine and symmetric evidence and inverse-event transport,
then the pinned historical reports, replay code and environment list.
The last snapshots corrected relative paths, supplied status links and
bound the final five additional dependency checks. Each successful job
records its snapshot. Each verified checker, local import and comparison
reference is digest-matched to the final file. The only changes to
previously shipped inputs were three status documents, two path fields in
a historical half-slice summary and the generator of those fields. The
audit utility's schedule digest was updated when the five checks were added.

The original half-slice v1 bundle pins the pre-5-December version of
corrected-local-bifurcation.md. Removing only the six-line scope addition
reproduces its historical digest. The v2 bundle pins the current text.
Both are retained. The hygiene scan checked file membership, explicit
local home paths, private-key headers and common token patterns.
The 16 unsuccessful attempts remain listed separately. Three early
batch supervisors returned failure because they included these attempts.
Every failed task has a separate successful replay. Missing files
and a comparison of nested timing fields caused those failures. The
corrected half-slice comparison excludes only its five elapsed times.
The fixed suite compares the exact status, global flag, parameters,
configuration count and proof counts. The transverse job compares the
three computed proof sections. Two sparse scripts assert their results
directly. The remaining comparisons use the complete returned JSON where
a reference is supplied. Raw local resource logs are outside the export.

## Replay

Use CPython 3.13.4 with [the recorded packages](../requirements-m7.txt).
Preserve source bytes, including line endings, and use a short extraction
path. Run from the extracted problem directory. All output paths must be
fresh. The first command checks the receipt and rejects five corruptions.
The second recomputes the complete schedule, including long panel checks.

```powershell
python -B -X int_max_str_digits=0 experiments/check_m7_export.py
python -B solver/run_instrumented.py --log-dir run-log --interval 2 -- python -B experiments/replay_m7_export.py replay --workers 3
```

To run a subset append, for example, `--only sweep join seam activation low-exchange`
to the second command. The driver copies only listed inputs, checks each
SHA-256 and runs each job under a separate supervisor. Inspect
`replay/results.json` and the task directories under `replay/logs` for
stage events, interpreter CPU time, current and peak memory, standard
output, errors, exit status and recomputed data. Log samples are taken
every two seconds when the worker is still running. Runtime measurements
are observations from the audit machine and can vary across runs.
