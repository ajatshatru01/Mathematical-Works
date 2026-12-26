"""Build Moments and Chambers from a fresh copy of its complete local dependency chain."""
import argparse
from pathlib import Path
import subprocess
import sys
import time
import uuid

from run_m9_2_lean import ROOT, LAKE, save, compile_one, source
from run_m9_6_lean import worker as build_attainment, ATTAINMENT, load

MODULES97 = ["MaisO51.Moments", "MaisO51.Chambers"]


def worker(logs):
    print("Building the 9.6 prerequisites", flush=True)
    build_attainment(logs)
    previous = load(logs / ATTAINMENT / "completion.json")
    print("Checking truncated powers, cross moment and scalar extensions", flush=True)
    for i, name in enumerate(MODULES97, 1):
        compile_one(Path(previous["command"][0]), name, source(name), logs, i, len(MODULES97))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    else:
        logs = ROOT / "experiments/output" / ("m97-" + uuid.uuid4().hex)
        logs.mkdir(parents=True)
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        start = time.monotonic()
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
        save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
        sys.exit(result.returncode)
