"""Partial 9.13 audit. No claim of exhaustive escape or global finiteness."""
import argparse
from pathlib import Path
import re

from check_m9_2_spec import reject, require
from check_m9_12_selection import load, RESULT as BASE, verify as prior, inspect_module
from run_m9_2_lean import ROOT, audit_output, declarations, save, sha, source
from run_m9_13_lean import MODULES

V2 = ROOT / "certificates/milestone-8-7-escape-v2.json"
PAPER = ROOT / "formal/milestone-9-13-progress.md"
RESULT = ROOT / "certificates/milestone-9-13-progress-v1.json"


def compare(text, rows):
    blocks = re.findall(r"^theorem escape(\d+) (.*?) : False := by", text, re.M | re.S)
    require(len(blocks) == len(rows) == 9, "Wrong number of patterns")
    for i, ((number, block), row) in enumerate(zip(blocks, rows), 1):
        forms = re.findall(r"^    \(_?[EFPQ] : (.*?) = 0\)$", block, re.M)
        require(int(number) == i and forms == row, "Wrong leading forms in pattern " + str(i))


def verify(base, logs):
    require(prior(base) == load(BASE), "9.12 mismatch")
    require((logs / "exit.txt").read_text() == "0", "Worker failed")
    compiler = load(base / "MaisO51.WinnerCount/completion.json")["command"][0]
    rows = [[v.replace("**", "^") for v in case["forms"].values()]
            for chart in load(V2)["charts"] for case in chart["cases"]]
    text = source(MODULES[0]).read_text(encoding="utf8")
    compare(text, rows)
    for i in range(9):
        altered = rows.copy()
        altered[i] = rows[i][:-1] + ["0"]
        reject(compare, text, altered)
    reject(compare, text, rows[:-1])
    reject(declarations, "theorem fake : False := by sorry")
    reject(audit_output, "'test' depends on axioms: [oracle]", ["test"])
    axioms, proofs = {}, []
    for i, name in enumerate(MODULES, 1):
        folder = logs / name
        target = logs / "lib" / (name.replace(".", "/") + ".olean")
        path = source(name)
        meta = load(folder / "completion.json")
        require(meta["exit_code"] == 0 and meta["index"] == i and meta["total"] == len(MODULES)
                and meta["source_sha256"] == sha(path) and target.is_file()
                and meta["command"] == [compiler, "--root=" + str(ROOT / "formal"),
                                        "-DwarningAsError=true", "-o", str(target), str(path)]
                and not (folder / "stderr.log").read_bytes(), "Invalid build for " + name)
        audit, thms = inspect_module(path.read_text(encoding="utf8"),
                                     (folder / "stdout.log").read_text(encoding="utf8"))
        axioms.update(audit)
        proofs.extend(thms)
    require(len(axioms) == 28 and len(proofs) == 23, "Unexpected inventory")
    files = [BASE, V2, PAPER, ROOT / "results/milestone-8-7-isolation-audit.md",
             ROOT / "experiments/run_m9_13_lean.py", Path(__file__).resolve(), *map(source, MODULES)]
    return dict(scope="Partial 9.13. No global finiteness claim.", axioms=axioms, theorems=proofs,
                patterns=len(rows), forms=sum(map(len, rows)), negative_controls=12+len(MODULES),
                environment=load(BASE)["environment"]["lean"],
                source_sha256={p.relative_to(ROOT).as_posix(): sha(p) for p in files})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, type=Path)
    parser.add_argument("--run-dir", required=True, type=Path)
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    report = verify(args.base.resolve(), args.run_dir.resolve())
    if args.write_new:
        save(RESULT, report)
    require(report == load(RESULT), "Progress receipt changed")
    print("Partial 9.13 verified.", len(report["theorems"]), "theorems,",
          report["forms"], "leading forms,", report["negative_controls"], "negative controls.")
