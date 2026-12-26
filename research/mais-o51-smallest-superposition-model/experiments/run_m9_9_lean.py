"""Build the 9.2 specification and 9.9 certificate proofs from source."""
import argparse
from pathlib import Path
import subprocess
import sys
import time
import uuid

from check_m9_2_spec import load
from run_m9_2_lean import ROOT, LAKE, save, compile_one, source, worker as build_spec

MODULES99 = ["MaisO51.SignCover", "MaisO51.RootBounds", "MaisO51.RootCertificates"]


def worker(logs):
    print("Building the 9.2 specification and axiom audit", flush=True)
    build_spec(logs, "Audit92", None)
    previous = load(logs / "Audit92" / "completion.json")
    print("Checking sign covers, contraction and root certificates", flush=True)
    for i, name in enumerate(MODULES99, 1):
        compile_one(Path(previous["command"][0]), name, source(name), logs, i, len(MODULES99))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    else:
        logs = ROOT / "experiments/output" / ("m99-" + uuid.uuid4().hex)
        logs.mkdir(parents=True)
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        start = time.monotonic()
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
        save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
        sys.exit(result.returncode)
