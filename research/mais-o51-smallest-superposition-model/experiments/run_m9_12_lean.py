"""Build selection, orbit recovery and conditional counting with all local dependencies from source."""
import argparse
from pathlib import Path
import subprocess
import sys
import time
import uuid

from run_m9_2_lean import ROOT, LAKE, save, compile_one, source
from run_m9_11_lean import worker as build_charts, MODULES911, load

MODULES912 = ["MaisO51.Selection", "MaisO51.OrbitRecovery", "MaisO51.WinnerCount"]


def worker(logs):
    print("Building the 9.11 prerequisites", flush=True)
    build_charts(logs)
    previous = load(logs / MODULES911[-1] / "completion.json")
    print("Checking value selection, orbit bijections and conditional counts", flush=True)
    for i, name in enumerate(MODULES912, 1):
        compile_one(Path(previous["command"][0]), name, source(name), logs, i, len(MODULES912))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    else:
        logs = ROOT / "experiments/output" / ("m912-" + uuid.uuid4().hex)
        logs.mkdir(parents=True)
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        start = time.monotonic()
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
        save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
        sys.exit(result.returncode)
