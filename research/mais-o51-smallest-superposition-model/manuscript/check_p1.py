"""Read-only checks for the P1 provenance snapshot. Run from any directory."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REV = "7b2301d561e3705359fdf679a2cd8ff9d684969e"
M7 = "certificates/milestone-7-export-audit-v1.json"
M8 = "certificates/milestone-8-10-inputs-v1.json"
FINAL = "certificates/milestone-8-10-assembly-v1.json"
AUDIT = "certificates/adversarial-audit-7b2301d.json"
DAG = "certificates/milestone-8-2-dependencies-v1.json"
ESCAPE = "certificates/milestone-8-7-escape-v2.json"
MATRIX = "manuscript/p1-claims.md"
PAPER = "results/milestone-8-10-master-theorem.md"
EXTRA = set("LOW SEPARATE RESTRICT LEAN STRICTCUT ANCHOR LITERAL SPARSE HALF PATTERN".split())
CORE = set("T1 T2 T3 T4 T5 T6".split())
EXCLUDED = set("COERCIVE FREEBIAS PRINTED ALLREGULAR BENCH CENSUS".split())
DENIED = {ESCAPE.replace("v2", "v1"), "results/positive-sign-bias-structure.md",
          "certificates/fiber-equation-audit-v1.json", "certificates/milestone-9-1-lean-v1.json",
          "certificates/milestone-9-17-engine-v1.json"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local(name):
    path = (ROOT / name).resolve()
    require(path.is_relative_to(ROOT) and path.is_file(), name)
    return path


def read(name):
    return json.loads(local(name).read_bytes())


def hashes(expected):
    for name, digest in expected.items():
        require(hashlib.sha256(local(name).read_bytes()).hexdigest() == digest,
                "SHA-256 mismatch in " + name)


def matrix(text, old, locked):
    rows, group = {}, None
    for line in text.splitlines():
        if line.startswith("## "):
            group = line[3:]
        if not line.startswith("| ") or line.startswith("| ID |"):
            continue
        fields = [x.strip() for x in line.strip("|").split("|")]
        require(len(fields) == 7 and all(fields), "Incomplete matrix row")
        key, status, deps, claim, proof, evidence, risk = fields
        require(group in CORE | {"Case", "Record", "Optional", "Excluded", "Historical"}, key)
        require(key not in rows and status in set("ACIEDU"), key)
        require((group == "Excluded") == (key in EXCLUDED) == (status in {"D", "U"}), key)
        if key in EXCLUDED:
            require(status == old[key]["status"], key)
        links = set()
        for cell in (proof, evidence):
            paths = re.findall(r"\]\(\.\./([^)]+)\)", cell)
            require(paths and not DENIED.intersection(paths), "Missing or superseded evidence " + key)
            require(set(paths) <= locked, "Unpinned evidence " + key)
            links.update(paths)
        rows[key] = (group, set() if deps == "-" else set(deps.split()), links)
    require(len(old) == 61 and set(rows) == set(old) | EXTRA, "Register coverage")
    require(ESCAPE in rows["ISOLATE"][2], "Exact escape proof missing")
    require("results/milestone-8-2-lemmas.md" in rows["BARRIER"][2], "T38 correction missing")
    require("certificates/milestone-8-7-count-v1.json" in rows["BOUND"][2], "Lifted count missing")
    done = set()
    for key, (group, deps, _) in rows.items():
        require(deps <= done, "Unknown, cyclic or forward parent " + key)
        require(not deps & EXCLUDED, "Excluded parent " + key)
        if group in CORE:
            require(all(rows[d][0] in CORE for d in deps), "Noncore parent " + key)
        done.add(key)
    return rows


def rejection(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("Corrupt input was accepted")


def main():
    lock = read("manuscript/p1-lock.json")
    base, late = lock["theorem_files"], lock["post_commit_audit"]
    require(lock["commit"] == REV and base[PAPER] ==
            "1b2c860cab771b2275202f137c93c1c0592b2a4e8e90f0cbca377d8561439ea7", "Version")
    require(set(late) == {AUDIT, "results/adversarial-audit-7b2301d.md",
            "experiments/audit_polygon_loss.py", "experiments/audit_polygon_isolation.py"}, "Audit files")
    require(not set(base) & set(late), "Provenance overlap")
    require(set(lock["planning"]) == {"manuscript/P1.md", MATRIX, "manuscript/check_p1.py"}, "Plan")
    scope = local("manuscript/P1.md").read_text("utf8")
    require(all(str(v) in scope for v in lock["upstream"].values()) and lock["credit"] in scope, "Scope")
    for name in re.findall(r"\]\(([^)]+)\)", scope):
        if not name.startswith("https://"):
            local("manuscript/" + name)
    old = read(DAG)["nodes"]
    text = local(MATRIX).read_text("utf8")
    locked = set(base) | set(late)
    tests = [text.replace("| LAW |", "| UNKNOWN |", 1),
             text.replace("| A | - |", "| A | LAW |", 1),
             text.replace("escape-v2.json", "escape-v1.json"),
             text.replace("| A | AXIS SCALAR |", "| A | AXIS SCALAR COERCIVE |", 1),
             text.replace("| A | MOMENT | For α", "| A | PRINTED | For α"),
             text.replace("milestone-8-7-count-v1.json", "fiber-equation-audit-v1.json")]
    for bad in tests:
        require(bad != text, "Stale control")
        rejection(matrix, bad, old, locked)
    rejection(hashes, {PAPER: "0"*64})
    rows = matrix(text, old, locked)
    require(len(rows) == 71, "Wrong count")
    for group in (base, late, lock["planning"]):
        hashes(group)
    m7, m8, final, audit = map(read, (M7, M8, FINAL, AUDIT))
    require(audit["commit"] == REV and len(m7["files"]) == 858 and len(m8["sha256"]) == 183, "Input inventory")
    require(len(final["direct_links"]) == 54 and final["counts"] ==
            {"contributions":[300,240,100], "orbit_bound":640, "physical_bound":1284}, "Final result")
    require(ESCAPE in m8["receipts"] and ESCAPE.replace("v2", "v1") not in m8["sha256"], "Escape")
    seen = {}
    for record in (m7["files"], m8["sha256"], final["direct_links"], final["source_sha256"],
                   audit["source_sha256"]):
        for name, digest in record.items():
            require(seen.setdefault(name, digest) == digest, "Conflicting receipts " + name)
    hashes(seen)
    fresh = set(audit["m7_selected"])
    require(len(fresh)==9 and sorted(fresh)==lock["rerun_m7"], "Fresh scope")
    require(len(m7["jobs"])==109 and set(m7["receipts"])==set(m7["jobs"]) and
            fresh <= set(m7["jobs"]) and sorted(set(m7["jobs"])-fresh)==lock["inherited_m7"], "Inherited scope")
    require(set(audit["m8"])==set(m8["jobs"]) | {"10_master"} and len(audit["m8"])==25, "M8 schedule")
    require(set(audit["fresh"])=={"audit_polygon_loss.py","audit_polygon_isolation.py"}, "Fresh audits")
    for row in [audit["m7_completion"], *audit["m7_selected"].values(), *audit["m8"].values(),
                *audit["fresh"].values()]:
        require(row["exit_code"] == 0, "Recorded failure")
    print(f"P1 passed. {len(rows)} claims, {len(seen)} distinct receipt inputs, {len(locked)} direct pins.")
    print("7 corruptions rejected. M8 25/25 recorded, M7 9 rerun and 100 inherited. No proofs rerun.")


if __name__ == "__main__":
    main()
