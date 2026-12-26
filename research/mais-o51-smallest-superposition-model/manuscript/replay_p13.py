"""Verify the evidence payload, optionally checking it out and replaying its checks."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_p1 import ROOT, REV, require, rejection

MANIFEST = Path(__file__).with_name("p13-inputs.json")
STAGES = ("check_m7_completion", "audit_polygon_loss", "audit_polygon_isolation")


def verify(root, data, exact=False):
    require(data["revision"] == REV, "Unexpected research revision")
    files = data["files"]
    require(set(data["overlay"]) <= files.keys(), "Missing overlay")
    if exact:
        actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
        require(actual == files.keys(), f"Membership mismatch {sorted(actual ^ files.keys())[:5]}")
    for name, digest in files.items():
        path = (root / name).resolve()
        require(path.is_relative_to(root) and path.is_file(), name)
        require(sha256(path.read_bytes()).hexdigest() == digest, "Changed " + name)
    lock = json.loads((root / "manuscript/p1-lock.json").read_bytes())
    for key in ("post_commit_audit", "planning", "theorem_files"):
        require(lock[key].items() <= files.items(), key)
    print(f"Verified {len(files)} input hashes", flush=True)


def checkout(home, data):
    # A private index contains only the problem subtree at the research revision.
    dest = home / "src"
    dest.mkdir()
    env = dict(os.environ, GIT_INDEX_FILE=str(home / "index"))
    prefix = subprocess.check_output(["git","rev-parse","--show-prefix"], cwd=ROOT,
                                     text=True).strip().rstrip("/")
    for args in (["read-tree", REV + ":" + prefix],
                 ["checkout-index", "--all", "--prefix=" + dest.as_posix() + "/"]):
        subprocess.run(["git", *args], cwd=ROOT.parents[1], env=env, check=True)
    for name in data["overlay"]:
        target = dest / name
        require(target.resolve().is_relative_to(dest) and not target.exists(), name)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, target)
    verify(dest, data, exact=True)
    return dest


def replay(root, home, workers):
    sys.path.insert(0, str(root / "solver"))
    from run_instrumented import run
    os.chdir(root)
    os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    names = json.loads((root / "certificates/milestone-8-10-inputs-v1.json").read_bytes())["jobs"]
    jobs = {n: ["experiments/replay_m8_assembly.py","--worker",n] for n in names + ["10_master"]}
    jobs.update({n: ["experiments/" + n + ".py"] for n in STAGES})
    jobs.update({n: ["manuscript/" + n + ".py"] for n in ["check_p1","check_p7"]})
    # Publish the interpreter PID even for older checkers without progress hooks.
    boot = ("import sys,runpy,pathlib;sys.argv=sys.argv[1:];"
            "sys.path[:0]=[str(pathlib.Path(sys.argv[0]).resolve().parent),"
            "str(pathlib.Path('solver').resolve())];import progress_log;"
            "runpy.run_path(sys.argv[0],run_name='__main__')")
    cmd = [sys.executable,"-I","-B","-X","utf8","-X","int_max_str_digits=0","-c",boot]
    failed = []
    with (home/"jobs.jsonl").open("x", encoding="utf8", buffering=1) as output:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            pending = {pool.submit(run, cmd+args, home/key, 1): key for key,args in jobs.items()}
            for i, future in enumerate(as_completed(pending), 1):
                key = pending[future]
                code = future.result()
                print(f"[{i}/{len(jobs)}] {key} exit {code}", flush=True)
                output.write(json.dumps(dict(job=key,exit_code=code))+"\n")
                if code:
                    failed.append(key)
    require(not failed, f"Failed jobs {failed}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", action="store_true", help="use a fresh private Git index")
    parser.add_argument("--run", action="store_true", help="execute the 30 checks")
    parser.add_argument("--workers", type=int, default=3)
    args = parser.parse_args()
    data = json.loads(MANIFEST.read_bytes())
    verify(ROOT, data)
    bad = dict(data["files"])
    bad[".gitattributes"] = "0"*64
    rejection(verify, ROOT, dict(data, files=bad))
    rejection(verify, ROOT, dict(data, files={}))
    if args.checkout or args.run:
        build = ROOT / "manuscript/build"
        build.mkdir(exist_ok=True)
        home = Path(tempfile.mkdtemp(prefix="p13-", dir=build))
        print(home, flush=True)
        source = checkout(home,data) if args.checkout else ROOT
        if args.run:
            replay(source, home, args.workers)
            verify(source, data, exact=args.checkout)
