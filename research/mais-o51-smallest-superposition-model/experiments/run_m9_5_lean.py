"""Build Scalar from a fresh copy of its complete local dependency chain."""
import argparse
from pathlib import Path
import subprocess
import sys
import time
import uuid

from run_m9_2_lean import ROOT, LAKE, save, compile_one, source
from run_m9_4_lean import worker as build_reduction, REDUCTION, load

SCALAR = "MaisO51.Scalar"


def worker(logs):
    print("Building the 9.4 prerequisites", flush=True)
    build_reduction(logs)
    previous = load(logs / REDUCTION / "completion.json")
    print("Checking scalar integration, optimization and axioms", flush=True)
    compile_one(Path(previous["command"][0]), SCALAR, source(SCALAR), logs, 1, 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    else:
        logs = ROOT / "experiments/output" / ("m95-" + uuid.uuid4().hex)
        logs.mkdir(parents=True)
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        start = time.monotonic()
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
        save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
        sys.exit(result.returncode)
