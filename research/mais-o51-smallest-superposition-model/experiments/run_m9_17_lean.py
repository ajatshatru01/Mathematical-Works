"""Instrumented build against a verified 9.16 progress prefix."""
import argparse
import os
import shutil
from pathlib import Path
import subprocess
import sys
import uuid

from run_m9_2_lean import LAKE, ROOT, compile_one, source
from check_m9_16_phases import load, RESULT, verify

MODULES = ["MaisO51.AlgebraicCodes","MaisO51.GcdPivots","MaisO51.PivotMatrix","MaisO51.ThomIntervals","MaisO51.ThomSection","MaisO51.ThomCells","MaisO51.SignLift","MaisO51.RowTransfer","MaisO51.PositiveRemainder","MaisO51.RemainderBranches","MaisO51.ProjectionData","MaisO51.ProjectionStep","MaisO51.FiniteProjection","MaisO51.FormulaSigns","MaisO51.SignFormula","MaisO51.ChartTerms","MaisO51.QuantifierElimination","MaisO51.SignStack"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--prefix", type=Path, required=True)
    parser.add_argument("--disappearance", type=Path, required=True)
    parser.add_argument("--count", type=Path, required=True)
    parser.add_argument("--isolation", type=Path, required=True)
    parser.add_argument("--common", type=Path, required=True)
    parser.add_argument("--bounds", type=Path, required=True)
    parser.add_argument("--ratio", type=Path, required=True)
    parser.add_argument("--fixed", type=Path, required=True)
    parser.add_argument("--phases", type=Path, required=True)
    parser.add_argument("--only", choices=MODULES)
    parser.add_argument("--worker", type=Path)
    args = parser.parse_args()
    base = args.base.resolve()
    if not args.worker:
        if verify(args.prefix.resolve(), base, args.fixed.resolve(), args.ratio.resolve(), args.bounds.resolve(), args.common.resolve(), args.isolation.resolve(), args.count.resolve(), args.disappearance.resolve(), args.phases.resolve()) != load(RESULT):
            raise ValueError("9.16 progress mismatch")
        logs = ROOT / "experiments/output" / ("m917-" + uuid.uuid4().hex)
        logs.mkdir()
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--phases", str(args.phases.resolve()), "--disappearance", str(args.disappearance.resolve()), "--count", str(args.count.resolve()), "--isolation", str(args.isolation.resolve()), "--common", str(args.common.resolve()), "--bounds", str(args.bounds.resolve()), "--ratio", str(args.ratio.resolve()), "--fixed", str(args.fixed.resolve()), "--prefix", str(args.prefix.resolve()), "--base", str(base), "--worker", str(logs)]
        if args.only:
            cmd += ["--only", args.only]
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            status = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err).returncode
        (logs / "exit.txt").write_text(str(status), encoding="ascii")
        sys.exit(status)
    shutil.copytree(args.phases.resolve() / "lib", args.worker / "lib")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(args.worker / "lib"), os.environ["LEAN_PATH"]])
    lean = Path(load(args.prefix.resolve() / "MaisO51.WinnerCount/completion.json")["command"][0])
    jobs = [args.only] if args.only else MODULES
    for i, name in enumerate(jobs, 1):
        compile_one(lean, name, source(name), args.worker, i, len(jobs))


if __name__ == "__main__":
    main()
