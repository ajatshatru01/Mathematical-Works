"""Replay the named Milestone 8 checks with independent per-process logs."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "solver"))
from run_instrumented import run

GROUPS = [
    "objective", "identities dependencies", "master", "double_corners coverage",
    "reductions filters inverse selection", "boundary predicates threshold",
    "seam equations escape count", "projection lifting arithmetic rays",
    "fixed rays reconciliation",
]
INPUTS = [f"{k}_{name}" for k, group in enumerate(GROUPS, 1) for name in group.split()]
FINAL = "10_master"
SNAPSHOT = ROOT / "certificates/milestone-8-10-inputs-v1.json"


def script(job):
    return "experiments/check_m8_" + job + ".py"


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def inputs():
    """Bind the accepted receipts and their direct source lists before assembly."""
    files = {script(job) for job in INPUTS}
    files.update(["experiments/replay_m8_assembly.py", "solver/run_instrumented.py",
                  "solver/progress_log.py", "PROBLEM.md", "requirements-m7.txt"])
    receipts = []
    for job in INPUTS:
        if job in ("1_objective", "2_identities", "4_double_corners"):
            continue
        version = 2 if job == "7_escape" else 1
        name = job.replace("_", "-") if job != "3_master" else "3-assembly"
        rel = f"certificates/milestone-8-{name}-v{version}.json"
        receipts.append(rel)
        files.add(rel)
        for path, value in json.loads((ROOT / rel).read_bytes())["source_sha256"].items():
            if digest(path) != value:
                raise ValueError(f"{rel} conflicts with {path}")
            files.add(path)
    if any("escape-v1.json" in p for p in files):
        raise ValueError("Superseded leading forms")
    return dict(scope="8.1 through 8.9 receipts and direct inputs only", jobs=INPUTS,
                receipts=receipts, sha256={p: digest(p) for p in sorted(files)})


def check_inputs():
    current = inputs()
    if current != json.loads(SNAPSHOT.read_bytes()):
        raise ValueError("Assembly inputs changed")
    return current


def worker(job):
    from progress_log import stage
    path = ROOT / script(job)
    sys.argv = [str(path)]
    with stage("m8-" + job):
        runpy.run_path(str(path), run_name="__main__")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--inputs-only", action="store_true")
    modes.add_argument("--worker", choices=INPUTS + [FINAL], help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Replays require assertions")
    if args.worker:
        worker(args.worker)
        return
    check_inputs()
    jobs = INPUTS if args.inputs_only else INPUTS + [FINAL]
    directory = ROOT / "experiments/output" / ("m810-" + uuid.uuid4().hex)
    directory.mkdir()
    started = time.monotonic()
    with (directory / "jobs.jsonl").open("x", encoding="utf8", buffering=1) as log:
        for index, job in enumerate(jobs, 1):
            print(f"[{index}/{len(jobs)}] {job}", flush=True)
            cmd = [sys.executable, "-B", "-X", "int_max_str_digits=0", str(Path(__file__).resolve()),
                   "--worker", job]
            status = run(cmd, directory / job, 1)
            log.write(json.dumps(dict(job=job, exit_code=status, completed=index,
                                      total=len(jobs), elapsed=time.monotonic()-started)) + "\n")
            if status:
                raise SystemExit(status)
    check_inputs()
    print(f"Replayed {len(jobs)} checks. Logs in {directory}")


if __name__ == "__main__":
    main()
