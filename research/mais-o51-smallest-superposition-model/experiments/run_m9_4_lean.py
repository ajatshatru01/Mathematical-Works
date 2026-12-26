"""Rebuild the probability dependency chain and compile the scalar reduction."""
import argparse
from pathlib import Path
import subprocess
import sys
import time
import uuid

from run_m9_2_lean import ROOT, LAKE, save, compile_one, source
from run_m9_3_lean import worker as build_probability, PROOF as PROBABILITY, load

REDUCTION = "MaisO51.Reduction"


def worker(logs):
    print("Stage 1/2: fresh probability build", flush=True)
    build_probability(logs)
    # The first stage sets LEAN_PATH to this run's new library.
    previous = load(logs / PROBABILITY / "completion.json")
    print("Stage 2/2: scalar reduction and axiom audit", flush=True)
    compile_one(Path(previous["command"][0]), REDUCTION, source(REDUCTION), logs, 1, 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    else:
        logs = ROOT / "experiments/output" / ("m94-" + uuid.uuid4().hex)
        logs.mkdir(parents=True)
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        start = time.monotonic()
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
        save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
        sys.exit(result.returncode)
