# When does a penalty eliminate superposition?

**A proposed solution to [MAIS-O51](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md) · Utsav Ojha ([@ajatshatru01](https://github.com/ajatshatru01))**

[Read the master theorem and proof](results/milestone-8-10-master-theorem.md) · [Review the evidence](results/milestone-8-2-theorem-register.md) · [Inspect the Lean work](formal/README.md)

Two independent features compete for one hidden dimension. Each is zero with probability $S$ and otherwise uniform on $[0,1]$. The second feature has importance $I$. How large must the interference penalty $2\lambda w_1^2 w_2^2$ be before the network optimally stores only one feature?

This is a proposed mathematical solution for $0<S<1$, $I>0$ and $\lambda>0$. It combines analytic proofs with exact computer-assisted arguments. Independent review is welcome. Lean formalization is partial and paused at Milestone 9.18. This release makes no claim of external acceptance or priority.

## Main result

The [master theorem](results/milestone-8-10-master-theorem.md) gives an **implicit algebraic phase diagram**. It constructs polynomial conditions that select all global minimizers, recover both weights and biases, and retain exact ties. For rational or real-algebraic parameters it gives a finite exact decision procedure. For arbitrary real parameters it specifies the sets mathematically. No practical runtime bound is claimed.

Write $q=1-S$. The best configuration storing only one feature costs $A=\min(1,I)(q/3-q^2/4)$. The proposed threshold $C=\lambda_c(S,I)$ satisfies $0\le C<A$.

| Penalty | Global minimizers |
| --- | --- |
| $0<\lambda<C$ | Both features are stored with opposite-sign weights. |
| $\lambda=C>0$ | The best single-feature configurations win. Two-feature configurations can tie. |
| $\lambda>C$ | Only the best single-feature configurations win. |

When $C=0$, every positive penalty falls in the last row. An important distinction is that opposite signs allow unequal magnitudes. The [equal-magnitude argument](results/unequal-importance-antipodal-exclusion.md) shows that a winning pair with $w_2=-w_1\ne0$ requires $I=1$.

For example, at $S=3/5$ and $I=9/10$ there are **two, four, then two** winning configurations below, at and above the threshold. The count keeps simultaneous sign reversals distinct. See the [worked cases](results/milestone-8-9-case-reconciliation.md) and [Lean proof](formal/MaisO51/RayGlobal.lean).

## Review guide

1. Start with the [problem and conventions](PROBLEM.md) and the [master theorem](results/milestone-8-10-master-theorem.md). Sections 1–3 cover existence, candidate coverage and recovery. Sections 4–6 give the threshold, phase boundaries and exact procedure. Sections 7–8 distinguish examples from general arguments and list assumptions.
2. For targeted review, see the audits of [coverage](results/milestone-8-4-coverage-audit.md), [selection](results/milestone-8-5-selection-audit.md), [disappearance](results/milestone-8-6-disappearance-audit.md), [isolation](results/milestone-8-7-isolation-audit.md) and [exact decision](results/milestone-8-8-exact-decision-audit.md).
3. The [Milestone 7 audit](results/milestone-7-export-audit.md) records earlier global comparisons. The [Lean guide](formal/README.md) describes formal coverage and remaining work. Earlier status reports, including GITHUB_README.md, describe historical snapshots.

## Reproduce the mathematical checks

Use PowerShell from the repository root with Python 3.13.4. The commands below assume a fresh environment. Keep the checkout layout and file bytes intact because the receipts bind inputs by SHA-256.

~~~powershell
python -m venv .venv
$py = (Resolve-Path .venv/Scripts/python.exe).Path
Set-Location research/mais-o51-smallest-superposition-model
& $py -m pip install -r requirements-m7.txt
if ($LASTEXITCODE) { throw "Dependency installation failed" }
$logs = "experiments/output/assembly-" + [guid]::NewGuid().ToString("N")
& $py -B solver/run_instrumented.py --interval 1 --log-dir $logs -- $py -B -X int_max_str_digits=0 experiments/check_m8_10_master.py
if ($LASTEXITCODE) { throw "Assembly check failed" }
Get-Content "$logs/stdout.jsonl" -Tail 1
~~~

The focused check compares the final assembly with recorded inputs, references and witnesses. Expect three tasks, seven rules, 54 references and 16 rejected false claims. For the full Milestone 8 replay, continue in the same directory.

~~~powershell
& $py -B -X int_max_str_digits=0 experiments/replay_m8_assembly.py
if ($LASTEXITCODE) { throw "Milestone 8 replay failed" }
~~~

The replay writes per-job logs under `experiments/output/`. It checks the assembly and its supporting tests. Earlier global exclusions have their own replay procedures. The unrestricted anchor computation remains unrun. Passing these checks alone cannot establish every mathematical implication.

## Authorship and AI assistance

**Utsav Ojha (@ajatshatru01)** is the author and research lead. He selected the problem, directed the investigation, set the verification goals and oversaw the development of the proposed solution.

OpenAI Codex contributed substantially to mathematical reasoning, proof construction and revision, symbolic computations, certificate generation and checking, Lean formalization, debugging and writing. This assistance extended to the mathematical arguments themselves. The author welcomes independent scrutiny of the arguments, computations and their correspondence to the original question.

Please credit **Utsav Ojha, “Global minimizers and disappearance of superposition for MAIS-O51”**, and cite the exact repository commit reviewed. The original problem is from [Math for AI Safety, agenda A4](https://github.com/Math-for-AI-Safety/MAIS/tree/main/agendas/A4).
