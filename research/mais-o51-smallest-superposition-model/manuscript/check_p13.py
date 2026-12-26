"""Check the P13 computational release and produce a job-by-job audit table."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

from check_p1 import M7, M8, AUDIT, ROOT, read, require, rejection
from replay_p13 import MANIFEST, verify

HERE = Path(__file__).resolve().parent
# A job's role is distinct from its most recent execution date.
GROUPS = {
    "HALF global": "target_bias",
    "CASES global": "asymmetric third unequal coexistence",
    "ANCHOR global": "anchor",
    "LOW global": "lowray tieproof seamproof lowthreshold upperray activationband",
    "TEN threshold": "triple",
    "SEAM global": "seam",
    "SEAM local guards": "guard",
    "CASES transport": "roots symmetric established",
    "LOW cross-check": "activation low-exchange reconstruction",
    "DRIVER shortcut": "assembled",
    "TEN overlap": "half slopes",
    "Solver diagnostics": "correspondence contractcheck inputs transport rules exception",
    "Earlier isolation": "fibereq fibers",
    "Affine regularity": ("affbase affexact affmult afftrial affsummary affsat affcandidate affcusp "
                          "affgaps affbounds affchart affaxis affend affcuts affsparse fold"),
    "Balanced regularity": "symquartic symcover symlast",
    "Merger diagnostics": "mergers cusps positivecusps",
    "Interior regularity": ("biasregular mixed24 transverse upperC upperM ordinary bounds low paired "
        "diag m16 m18 m20 m22 c01 c02 c36 c69b joinc1011 joinc1114 joinm26r mix48 mix816 mix1624 "
        "mix2428 mix2830 m4a c29a norm0 norm1 quartich24 quartich2527 mixedcorner commoncorner "
        "extended diagonal panel low14a low2124b m26r h2527 low2426b c1114 h24 h27 low1821 c1011 "
        "h2124 low1518 h14 h1518 h1820 h20 join sweep"),
}


def check_history(index):
    m7, audit = read(M7), read(AUDIT)
    roles = {}
    for group, names in GROUPS.items():
        for key in names.split():
            require(key not in roles, key)
            roles[key] = group
    require(roles.keys() == m7["jobs"].keys() == m7["receipts"].keys(), "M7 job coverage")
    require(m7["files"].items() <= index.items(), "M7 dependency drift")
    require(len(roles.keys() - audit["m7_selected"].keys()) == 100, "Historical partition")
    rows = ["job\trole\tprior_audit\tchecker\tcomparison\tM7_seconds"]
    for key, (_, _, _, ref) in m7["jobs"].items():
        rec = m7["receipts"][key]
        source = rec["source_file"]
        require(source in index and (ref is None or ref in index), key)
        status = "selected" if key in audit["m7_selected"] else "inherited"
        rows.append("\t".join([key,roles[key],status,source,ref or "internal assertions",str(rec["seconds"])]))
        if ref and roles[key].split()[0] in {"LOW","CASES","ANCHOR","TEN","SEAM","HALF","DRIVER"}:
            check_sources(index, read(ref))
    for row in read("certificates/global-suite-replay.json")["results"]:
        require(index["experiments/output/"+row["report"]] == row["report_sha256"], row["report"])
    links = read(m7["jobs"]["lowray"][-1])["dependencies"]
    for name, job in zip(("tie","activation","activation_band","upper_ray","threshold"),
                         ("tieproof","seamproof","activationband","upperray","lowthreshold")):
        require(links[name] == index[m7["jobs"][job][-1]], name)
    sparse = read("certificates/unequal-sparse-all-rays-v1.json")
    region = "certificates/unequal-sparse-complete-region-v1.json"
    require(sparse["participation_dependency_sha256"] == index[region], "Sparse region")
    for data in (sparse, read(region), read("certificates/participating-sparse-output-v1.json")):
        check_sources(index,data)
    return "\n".join(rows)+"\n"


def check_sources(index, data):
    for key in ("source_hashes","core_input_hashes","evidence_sha256","entry_source_hashes"):
        prefix = "solver/" if key == "entry_source_hashes" else ""
        for path,digest in data.get(key,{}).items():
            require(index.get(prefix+path) == digest, path)


def formal(index):
    baseline = read("certificates/milestone-9-1-lean-v2.json")
    hashes = baseline["source_sha256"]
    hashes.pop("results/review-lean-output.txt")
    hashes["results/review-lean-public.txt"] = "a4e656cf2eb136ce90c1a90a38d9ab9bf26d43edba4c092b714b8600bbe2a98f"
    hashes.update({"formal/environment/"+p:h for p,h in baseline["shared_project_sha256"].items()})
    require(hashes.items() <= index.items(), "Baseline public sources")
    engine = read("certificates/milestone-9-17-engine-v2.json")
    require(engine["source_sha256"].items() <= index.items(), "Engine sources")
    require(all(set(ax) <= {"propext","Classical.choice","Quot.sound"}
                for ax in engine["axioms"].values()), "Recorded engine axioms")


def additional_sources(index):
    # Some worked cases depend on comparisons beyond the historical job list.
    notes = ["4-" + name for name in (
        "dense-and-crossing dense-rays symmetric-family explicit-coexistence-band "
        "low-ray-exchange intermediate-disappearance intermediate-rays global-crossing "
        "central-rays sparse-exchange upper-rays sparse-tail-curve").split()]
    notes.extend(["5-finite-threshold", "6-sparse-complete-region"])
    scripts = set()
    for name in notes:
        proof = (ROOT / "results" / ("milestone-"+name+".md")).read_text("utf8")
        for entry in re.findall(r"[\w-]+\.(?:py|cpp)", proof):
            require(any(folder+"/"+entry in index for folder in ("experiments","solver","algebraic")),
                    "Missing worked-case source "+entry)
            scripts.add(entry)
    print(f"Located {len(scripts)} named programs across {len(notes)} case notes.")


def check_run(report):
    jobs = set(read(M8)["jobs"]) | {"10_master","check_p1","check_p7","check_m7_completion",
                                  "audit_polygon_loss","audit_polygon_isolation"}
    require(report["jobs"].keys() == jobs and len(jobs) == 30, "Incomplete clean replay")
    require(report["manifest"] == sha256(MANIFEST.read_bytes()).hexdigest(), "Payload changed")
    for job, result in report["jobs"].items():
        require(result["exit_code"] == 0 and result["seconds"] > 0, job)
        require(result["output"] and len(result["stdout_sha256"]) == 64, job)


if __name__ == "__main__":
    data = json.loads(MANIFEST.read_bytes())
    verify(ROOT, data)
    index = data["files"]
    table = check_history(index)
    formal(index)
    additional_sources(index)
    report = read("manuscript/p13-replay.json")
    check_run(report)
    jobs = report["jobs"].copy()
    jobs.pop("audit_polygon_loss")
    rejection(check_run, dict(report,jobs=jobs))
    jobs["7_escape"] = dict(jobs["7_escape"],exit_code=1)
    rejection(check_run, dict(report,jobs={**report["jobs"],"7_escape":jobs["7_escape"]}))
    rejection(check_history, dict(index, **{"certificates/unequal-low-complete-ray-v6.json":"0"*64}))
    path = HERE / "p13-history.tsv"
    if sys.argv[1:] == ["--write-table"]:
        with path.open("x",encoding="utf8",newline="\n") as stream:
            stream.write(table)
    require(path.read_bytes() == table.encode(), "Historical inventory mismatch")
    print("109 historical jobs, 30 clean exits, public Lean source pins and three controls passed.")
