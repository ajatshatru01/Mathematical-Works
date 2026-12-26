"""Instrumented build against a verified 9.12 prefix."""
import argparse
import os
import shutil
from pathlib import Path
import subprocess
import sys
import uuid

from run_m9_2_lean import LAKE, ROOT, compile_one, source
from check_m9_12_selection import load, RESULT, verify

MODULES = ["MaisO51.Escape", "MaisO51.Isolation"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--only", choices=MODULES)
    parser.add_argument("--worker", type=Path)
    args = parser.parse_args()
    base = args.base.resolve()
    if not args.worker:
        if verify(base) != load(RESULT):
            raise ValueError("9.12 mismatch")
        logs = ROOT / "experiments/output" / ("m913-" + uuid.uuid4().hex)
        logs.mkdir()
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--base", str(base), "--worker", str(logs)]
        if args.only:
            cmd += ["--only", args.only]
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            status = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err).returncode
        (logs / "exit.txt").write_text(str(status), encoding="ascii")
        sys.exit(status)
    shutil.copytree(base / "lib", args.worker / "lib")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(args.worker / "lib"), os.environ["LEAN_PATH"]])
    lean = Path(load(base / "MaisO51.WinnerCount/completion.json")["command"][0])
    jobs = [args.only] if args.only else MODULES
    for i, name in enumerate(jobs, 1):
        compile_one(lean, name, source(name), args.worker, i, len(jobs))


if __name__ == "__main__":
    main()
