# Lean verification of MAIS-O51

[Research overview](../README.md) · [Mathematical proof](../results/milestone-8-10-master-theorem.md) · [Formal targets](MaisO51/Targets.lean)

**Partial formalization, paused during 9.18.** The [baseline](milestone-9-1-baseline.md) defines the obligations. The full `MasterStatement` has no completed end-to-end Lean proof in this release.

| Topic | Where to start |
| --- | --- |
| Physical loss, axes and compactness | [9.6](milestone-9-6-attainment.md) and `MaisO51.attainment_target` |
| Global selection and finite winners | [9.12](milestone-9-12-selection.md), [9.13](milestone-9-13-isolation.md) and [9.14](milestone-9-14-count.md) |
| Critical threshold | [9.15](milestone-9-15-disappearance.md) and `MaisO51.disappearance_target` |
| Phase predicates and algebraic machinery | [9.16](milestone-9-16-phases.md) and [9.17](milestone-9-17-engine.md) |
| Worked examples | [9.18 progress](milestone-9-18-cases.md), `MaisO51.ray_count_all`, `MaisO51.ray_count_dual` and `MaisO51.act_physical_root` |

The case tracker records individual builds and a joint import. The activation root result gives local uniqueness for reduced equations. Global comparisons, parts of the equal-importance and sparse classifications, the singular example and final integration remain open in Lean.

## Replay setup

Use the Python environment from the [research overview](../README.md). The drivers expect a separate Lake working directory at the repository root. For a **fresh checkout** with Elan and Git installed, run the following in PowerShell from the repository root. The three environment files reproduce the hashes in the [baseline receipt](../certificates/milestone-9-1-lean-v2.json). Lean is pinned to 4.19.0.

~~~powershell
$problem = "research/mais-o51-smallest-superposition-model"
$py = (Resolve-Path .venv/Scripts/python.exe).Path
New-Item -ItemType Directory -Path formal -ErrorAction Stop
Copy-Item "$problem/formal/environment/*" -Destination formal
Push-Location formal
try {
    lake exe cache get
    if ($LASTEXITCODE) { throw "Mathlib cache setup failed" }
} finally { Pop-Location }
Set-Location $problem
$run = & $py -B -X utf8 experiments/run_m9_1_lean.py
if ($LASTEXITCODE) { throw $run }
$logs = "experiments/output/public-baseline-" + [guid]::NewGuid().ToString("N")
& $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B -X utf8 experiments/check_m9_1_public.py --run-dir $run[0]
if ($LASTEXITCODE) { throw "Baseline check failed" }
~~~

For an existing matching Lake environment, skip the directory creation and setup. The [public checker](../experiments/check_m9_1_public.py) uses a [transcript](../results/review-lean-public.txt) with one local working-directory line replaced. It checks the public digest, all 21 historical axiom lines against the build and the rest of the original receipt. The historical 9.1 command expects the private original. Use the public command above in its place.

Continue with [9.2](milestone-9-2-specification.md) and the subsequent numbered replay instructions in the same shell. These drivers compile the problem sources explicitly. Machine-specific logs, caches, compiled files and the private transcript are excluded. Replaying 9.18 from scratch can take hours.
