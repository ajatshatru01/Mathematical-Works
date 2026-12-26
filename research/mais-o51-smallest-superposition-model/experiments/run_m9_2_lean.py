"""Compile the problem-specific Lean modules in the pinned shared Lake environment."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import uuid

from run_m9_1_lean import ROOT, LAKE, SOURCE, save, sha, stats

FORMAL = SOURCE.parent
MODULES = ["MaisO51", "MaisO51.Model", "MaisO51.Phases", "MaisO51.Exact",
           "MaisO51.Targets", "MaisO51.Checks", "Audit92"]
RECEIPT = ROOT / "certificates/milestone-9-1-lean-v2.json"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def source(module):
    return FORMAL / (module.replace(".", "/") + ".lean")


def compile_one(lean, module, path, logs, index, total):
    folder = logs / module
    folder.mkdir()
    target = logs / "lib" / (module.replace(".", "/") + ".olean")
    target.parent.mkdir(exist_ok=True, parents=True)
    root = logs if module == "Audit92" else FORMAL
    cmd = [str(lean), "--root="+str(root), "-DwarningAsError=true", "-o", str(target), str(path)]
    print(f"[{index}/{total}] {module}", flush=True)
    start = time.monotonic()
    with (folder / "stdout.log").open("xb") as out, (folder / "stderr.log").open("xb") as err, \
            (folder / "stats.jsonl").open("x", encoding="utf8", buffering=1) as stream:
        child = subprocess.Popen(cmd, cwd=LAKE, stdout=out, stderr=err)
        record = dict(pid=child.pid, command=cmd, source_sha256=sha(path), index=index, total=total)
        save(folder / "run.json", record)
        while child.poll() is None:
            sample = dict(module=module, pid=child.pid, elapsed=time.monotonic()-start)
            try:
                sample.update(stats(child.pid))
            except (ValueError, OSError) as error:
                sample["sampling_error"] = str(error)
            stream.write(json.dumps(sample)+"\n")
            try:
                child.wait(timeout=0.75)
            except subprocess.TimeoutExpired:
                pass
    record.update(exit_code=child.returncode, elapsed=time.monotonic()-start)
    save(folder / "completion.json", record)
    if child.returncode or not target.is_file() or sha(path) != record["source_sha256"]:
        raise RuntimeError(f"Build failed or input changed in {folder}")
    print(f"Completed {index}/{total}", flush=True)


def audit_output(output, expected):
    found = {}
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        if match is None or match[1] in found:
            raise ValueError("Unexpected audit output: " + line)
        used = match[2].split(", ") if match[2] else []
        if not set(used) <= ALLOWED:
            raise ValueError("Unapproved axioms for " + match[1])
        found[match[1]] = used
    if list(found) != expected:
        raise ValueError("Incomplete axiom inspection")
    return found


def declarations(text):
    if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|opaque|extern)\b", text):
        raise ValueError("Forbidden proof shortcut")
    return re.findall(r"^(?:noncomputable )?(?:def|abbrev|theorem|structure|inductive) ([\w.]+)", text, re.M)


def worker(logs, last, reuse):
    receipt = json.loads(RECEIPT.read_bytes())
    for path, digest in receipt["shared_project_sha256"].items():
        if sha(LAKE / path) != digest:
            raise ValueError("Lake project changed: " + path)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LAKE, text=True).strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    rev = subprocess.check_output(["git", "-C", LAKE / ".lake/packages/mathlib",
                                   "rev-parse", "HEAD"], text=True).strip()
    if not version.startswith("Lean (version 4.19.0,") or rev != receipt["environment"]["mathlib"]:
        raise ValueError("Unexpected Lean version or Mathlib revision")
    if sha(SOURCE) != receipt["environment"]["source_sha256"]:
        raise ValueError("9.1 source changed")
    (logs / "lib").mkdir()
    os.environ["LEAN_PATH"] = str(logs / "lib")+os.pathsep+os.environ.get("LEAN_PATH", "")
    jobs = MODULES[:MODULES.index(last)+1]
    hashes, names, reused = {}, [], []
    cache = Path(reuse) if reuse else None
    save(logs / "environment.json", dict(lean=version, mathlib=rev, jobs=jobs, reuse=reuse))
    for i, mod in enumerate(jobs, 1):
        if mod == "Audit92":
            path = logs / "Audit92.lean"
            path.write_text("import MaisO51.Checks\n" + "".join(
                "#print axioms "+name+"\n" for name in names), encoding="utf8")
        else:
            path = source(mod)
            hashes[mod] = sha(path)
            if mod != "MaisO51":
                names.extend("MaisO51."+n for n in declarations(path.read_text(encoding="utf8")))
            if cache and (cache / mod / "completion.json").is_file():
                prior = json.loads((cache / mod / "completion.json").read_bytes())
                if prior["exit_code"] == 0 and prior["source_sha256"] == hashes[mod]:
                    rel = Path("lib") / (mod.replace(".", "/")+".olean")
                    (logs / rel).parent.mkdir(exist_ok=True, parents=True)
                    shutil.copyfile(cache / rel, logs / rel)
                    (logs / mod).mkdir()
                    save(logs / mod / "completion.json",
                         dict(exit_code=0, source_sha256=hashes[mod], reused_from=str(cache)))
                    reused.append(mod)
                    print(f"[{i}/{len(jobs)}] Reused {mod}", flush=True)
                    continue
            cache = None
        compile_one(lean, mod, path, logs, i, len(jobs))
    if last == "Audit92":
        output = (logs / last / "stdout.log").read_text(encoding="utf8")
        save(logs / "audit.json", dict(sources=hashes, reused=reused, axioms=audit_output(output, names)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", choices=MODULES, default=MODULES[-1])
    parser.add_argument("--reuse", type=Path, help="Development only, copy unchanged prefix from a prior run")
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    reuse = str(args.reuse.resolve()) if args.reuse else None
    if args.worker:
        worker(args.worker, args.through, reuse)
        return
    logs = ROOT / "experiments/output" / ("m92-"+uuid.uuid4().hex)
    logs.mkdir(parents=True)
    print(logs, flush=True)
    cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
           "--worker", str(logs), "--through", args.through]
    if reuse:
        cmd.extend(["--reuse", reuse])
    start = time.monotonic()
    with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
        result = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err)
    save(logs / "completion.json", dict(exit_code=result.returncode, elapsed=time.monotonic()-start))
    if result.returncode:
        raise SystemExit(result.returncode)
    print("Lean build completed through "+args.through)


if __name__ == "__main__":
    main()
