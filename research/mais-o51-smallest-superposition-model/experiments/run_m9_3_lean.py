"""Build Probability and every local import from source, using the pinned shared Lake project."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time
import uuid

from check_m9_2_spec import RESULT as SPEC, load, require
from run_m9_2_lean import LAKE, RECEIPT, ROOT, compile_one, save, sha, source

PROOF = "MaisO51.Probability"
JOBS = ["MaisO51", "MaisO51.Model", "MaisO51.Phases", "MaisO51.Exact", "MaisO51.Targets", PROOF]


def worker(logs):
    spec = load(SPEC)
    for name, digest in load(RECEIPT)["shared_project_sha256"].items():
        require(sha(LAKE / name) == digest, "Changed project input " + name)
    for mod in JOBS[:-1]:
        require(sha(source(mod)) == spec["modules"][mod], "Changed dependency " + mod)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LAKE, text=True).strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    rev = subprocess.check_output(["git", "-C", LAKE / ".lake/packages/mathlib",
                                   "rev-parse", "HEAD"], text=True).strip()
    require(version == spec["environment"]["lean"] and rev == spec["environment"]["mathlib"],
            "Unexpected Lean or Mathlib version")
    save(logs / "environment.json", dict(lean=version, mathlib=rev, jobs=JOBS))
    (logs / "lib").mkdir()
    os.environ["LEAN_PATH"] = str(logs / "lib") + os.pathsep + os.environ.get("LEAN_PATH", "")
    for i, mod in enumerate(JOBS, 1):
        compile_one(lean, mod, source(mod), logs, i, len(JOBS))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    else:
        logs = ROOT / "experiments/output" / ("m93-" + uuid.uuid4().hex)
        logs.mkdir(parents=True)
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        start = time.monotonic()
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
        save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
        sys.exit(result.returncode)
