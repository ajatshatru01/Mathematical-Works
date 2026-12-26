"""Build and audit the current Lean case proofs. This is a progress check."""
import argparse
import os
import shutil
import subprocess
import sys
import uuid
from pathlib import Path

from check_m9_17_engine import RESULT, inspect_module, load, require, verify
from run_m9_2_lean import ROOT, LAKE, compile_one, source, sha

STAGES = "prefix base fixed ratio bounds common isolation count disappearance phases engine".split()
MODULES = """
HalfTrials HalfRoot HalfRestricted HalfReduction AxisExamples ReciprocalCases
ReciprocalEvents SymmetricTie AsymmetricCases CaseIntegration
BoxBasis BoxMatrix HalfBoxTrial MixedBoxes SmallBoxes OuterBoxes LocalBoxes
HalfShape HalfSides HalfOuter HalfLocal HalfGlobal
FifthShape FifthHessian FifthAffineData FifthOtherData FifthDeriv FifthConvex
FifthBounds FifthGlobal TieShape TieSidesData TieLocalData TieOuterData TieSides TieLocal
TieSmallData TieOuter TieGlobal FourShape FourReverseData FourSideData FourMixedData FourReverse
FourForward FourBounds FourLocate FourPolynomial FourDeriv FourLowData FourHighData
FourCurvature FourConvex FourGlobal ThirdSides ThirdTensor ThirdPolynomial ThirdDeriv
ThirdLowData ThirdBounds ThirdLocate ThirdSample
ThirdHighData ThirdConvex ThirdConditional
NaturalBoxes CoexistBounds SymmetricTurn SymmetricSlope SymmetricStationary
SymmetricOrbit EqualBoundary
ThirdPart1 ThirdPart2 ThirdPart3 ThirdPart4 ThirdPart5 ThirdPart6 ThirdPart7
ThirdPart8 ThirdPart9 ThirdPart10 ThirdPart11 ThirdPart12 ThirdPart13 ThirdPart14
ThirdPart15 ThirdPart16 ThirdPart17 ThirdPart18 ThirdPart19 ThirdPart20
ThirdPart21 ThirdPart22 ThirdPart23 ThirdCover ThirdGlobal CoShape CoBackData
CoFrontData CoTensor CoPolynomial
CoDeriv CoCurvatureData CoBounds CoTaylor CoBack CoFront CoExclude CoQuad
CoLocal CoMidpoint CoFeasible PackBase PackedBoxes GridCheck LoGrid CoPart1
CoPart2 CoPart3 CoPart4 CoPart5 CoPart6 CoPart7
CoCover LoOrder CoUpper CoLocate CoCount
RayBounds RayAffineData RayAffine RayGap RayCeilingData RayCeiling RayRange
RayTrial RaySideBase RayLocate RayWindow MatrixPacking MatrixBox RayPolynomial
RaySide0 RaySide1 RaySide2
RaySide3 RaySide4 RaySide5 RayGradient RayConvex RayMatrix0 RayPositive0
RayOuter0 RayUnique0 RayMatrix1 RayOuter1 RayOuter2 LowRoot LowGrid LowSide
LowAffine
RayMatrix2 RayOuter3 RayOuter4 RaySide6 LowLower LowExclude LowEnd
RaySide7 RaySide8 RaySide9 RayAllSides RayOuter5 RayOuter6 RayOuter7 RayOuter8
RayMatrix3 RayMatrix4 RayMatrix5 RayPositive1 RayPositive2 RayPositive3
RayOuter9 RayOuter10 RayPositive4 RayPositive5 RayMatrix6
RayMatrix7 RayMatrix8 RayPositive6 CubeBounds
RayMatrix9 CubeFixed
ActData RayPositive9
RayMatrix10 RayPositive7 RayPositive8
RayPositive10 ActIdentity ActBox
RayGlobal
""".split()


def inspect(stage, name, compiler, index, total):
    module = "MaisO51." + name
    path = source(module)
    folder = stage / module
    out = stage / "lib" / "MaisO51" / (name + ".olean")
    meta = load(folder / "completion.json")
    require(meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
            "-DwarningAsError=true", "-o", str(out), str(path)], "Compiler mismatch")
    require(meta["exit_code"] == 0 and (meta["index"], meta["total"]) == (index, total)
            and out.is_file() and meta["source_sha256"] == sha(path)
            and not (folder / "stderr.log").read_bytes(), "Invalid build for " + name)
    return inspect_module(path.read_text(encoding="utf8"), (folder / "stdout.log").read_text(encoding="utf8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in STAGES:
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--worker", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    dirs = [getattr(args, key).resolve() for key in STAGES]
    compiler = load(dirs[0] / "MaisO51.WinnerCount/completion.json")["command"][0]
    if args.worker:
        shutil.copytree(dirs[-1] / "lib", args.worker / "lib")
        os.environ["LEAN_PATH"] = str(args.worker / "lib") + os.pathsep + os.environ["LEAN_PATH"]
        for i, name in enumerate(MODULES, 1):
            module = "MaisO51." + name
            compile_one(Path(compiler), module, source(module), args.worker, i, len(MODULES))
        return
    require(verify(*dirs) == load(RESULT), "9.17 dependency mismatch")
    if args.check:
        logs = args.check.resolve()
    else:
        logs = ROOT / "experiments/output" / ("m918-" + uuid.uuid4().hex)
        logs.mkdir()
        print(logs, flush=True)
        cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
               "--worker", str(logs)]
        for key, path in zip(STAGES, dirs):
            cmd.extend(["--" + key, str(path)])
        with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
            status = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err).returncode
        (logs / "exit.txt").write_text(str(status), encoding="ascii")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    for path in (dirs[-1] / "lib/MaisO51").glob("*.olean"):
        require(sha(path) == sha(logs / "lib/MaisO51" / path.name), "Changed dependency " + path.name)
    audits = [inspect(logs, name, compiler, i, len(MODULES)) for i, name in enumerate(MODULES, 1)]
    print("Progress check only.", sum(len(a) for a, _ in audits), "declarations,",
          sum(len(t) for _, t in audits), "theorems.")


if __name__ == "__main__":
    main()
