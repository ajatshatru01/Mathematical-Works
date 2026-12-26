"""Compile the unchanged 9.1 baseline and a read-only instrumentation copy in Lake."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
LAKE = ROOT.parents[1] / "formal"
SOURCE = ROOT / "formal/MaisO51.lean"
sys.path.insert(0, str(ROOT / "solver"))
from run_instrumented import stats


def save(path, data):
    with path.open("x", encoding="utf8", newline="\n") as f:
        json.dump(data, f, indent=2)
        f.write("\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(source):
    return re.findall(r"^(private theorem|theorem|noncomputable def) (\w+)", source, re.M)


def instrument(source):
    names = [name for _, name in inventory(source)]
    printed = re.findall(r"^#print axioms (\w+)$", source, re.M)
    extra = "".join(f"#print axioms {n}\n" for n in names if n not in printed)
    # Backtick quotations resolve the two private declarations in their own module.
    commands = ["run_cmd do", "  let localNames := #[" + ", ".join("ʼʼ"+n for n in names) + "]"]
    commands += [
        "  for n in localNames do",
        "    let info ← Lean.getConstInfo n",
        "    let refs := info.type.getUsedConstants ++",
        "      (info.value?.map (fun body => body.getUsedConstants)).getD #[]",
        "    for c in localNames do",
        '      if refs.contains c then Lean.logInfo m!"M91EDGE {n} {c}"',
        '    Lean.logInfo m!"M91DECL {n}"',
    ]
    end = "end MaisO51"
    if source.count(end) != 1 or not source.rstrip().endswith(end):
        raise ValueError("Unexpected namespace")
    return source.replace(end, extra + "\n".join(commands).replace("ʼ", chr(96)) + "\n" + end)


def compile_file(lean, source, logs, total):
    logs.mkdir()
    cmd = [str(lean), "--root=" + str(source.parent), "-o", str(logs / "MaisO51.olean"), str(source)]
    started = time.monotonic()
    print("Compiling", source, flush=True)
    with (logs / "stdout.log").open("xb") as out, (logs / "stderr.log").open("xb") as err, \
            (logs / "stats.jsonl").open("x", encoding="utf8", buffering=1) as samples:
        child = subprocess.Popen(cmd, cwd=LAKE, stdout=out, stderr=err)
        record = dict(command=cmd, pid=child.pid, source_sha256=sha(source), total_audits=total)
        save(logs / "run.json", record)
        while child.poll() is None:
            row = dict(pid=child.pid, elapsed=time.monotonic()-started,
                       printed=(logs / "stdout.log").read_bytes().count(b"depends on"))
            try:
                row.update(stats(child.pid))
            except (OSError, ValueError) as exc:
                row["sampling_error"] = str(exc)
            samples.write(json.dumps(row)+"\n")
            try:
                child.wait(timeout=0.5)
            except subprocess.TimeoutExpired:
                pass
    record.update(exit_code=child.returncode, elapsed=time.monotonic()-started)
    save(logs / "completion.json", record)
    if child.returncode:
        raise RuntimeError(f"Lean failed in {logs}")
    print(logs.name, "exit 0", flush=True)


def worker(logs):
    # Resolve the toolchain binary to monitor Lean itself rather than elan or Lake.
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LAKE, text=True).strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if sys.platform == "win32" else "lean")
    version = subprocess.check_output([lean, "--version"], cwd=LAKE, text=True).strip()
    mathlib = LAKE / ".lake/packages/mathlib"
    rev = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    save(logs / "environment.json", dict(lean=version, mathlib=rev, source_sha256=sha(SOURCE)))
    text = SOURCE.read_text(encoding="utf8")
    copy = logs / SOURCE.name
    copy.write_text(instrument(text), encoding="utf8", newline="\n")
    compile_file(lean, SOURCE, logs / "baseline", text.count("#print axioms"))
    compile_file(lean, copy, logs / "extended", len(inventory(text)))


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--worker":
        worker(Path(sys.argv[2]))
        return
    if len(sys.argv) != 1:
        raise ValueError("No arguments expected")
    logs = ROOT / "experiments/output" / ("m91-" + uuid.uuid4().hex)
    logs.mkdir(parents=True)
    print(logs, flush=True)
    cmd = ["lake", "env", sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
           "--worker", str(logs)]
    started = time.monotonic()
    with (logs / "lake.log").open("xb") as out, (logs / "lake-error.log").open("xb") as err:
        status = subprocess.run(cmd, cwd=LAKE, stdout=out, stderr=err).returncode
    save(logs / "completion.json", dict(command=cmd, exit_code=status, elapsed=time.monotonic()-started))
    if status:
        raise SystemExit(status)
    print("Both Lean builds completed.")


if __name__ == "__main__":
    main()
