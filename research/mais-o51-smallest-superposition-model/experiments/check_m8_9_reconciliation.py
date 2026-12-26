"""Check the statement changes, equal-importance rows and accepted evidence chain."""
from math import prod
import re

from check_m8_9_fixed import ROOT, cert, count, emit, match, pins, reject, run, stage
import check_m8_2_dependencies as dependencies

AUDITS = {
    4: ["coverage"],
    5: ["filters", "inverse", "reductions", "selection"],
    6: ["boundary", "predicates", "threshold"],
    7: ["equations", "escape", "count", "seam"],
    8: ["arithmetic", "lifting", "projection", "rays"],
}
ESCAPE = "certificates/milestone-8-7-escape-v2.json"


def check_escape(paths):
    selected = [p for p in paths if "milestone-8-7-escape-" in p]
    match(selected, [ESCAPE], "Only exact escape v2 accepted")


def products(rows):
    values = []
    for row in rows:
        product = prod(row["degrees"])
        n, extra = divmod(product, row["lifts"])
        match((n, extra), (row["per_assignment"], 0), "Lift count")
        values.append((row["chart"], row["assignments"], n))
    match(values, [("++-+", 1, 300), ("++--", 2, 120), ("++++", 2, 50)], "Assignments")
    return sum(a*n for _, a, n in values)


def diagram(text):
    # In the source table a feature-swap family includes both orientations.
    names = {"2 symmetric": (1, 0), "4 asymmetric": (2, 0),
             "6 tied": (3, 0), "4 axes": (0, 2)}
    def cell(entry):
        terms = entry.split(" + ")
        if any(t not in names for t in terms):
            raise ValueError("Unknown family")
        n, a = map(sum, zip(*(names[t] for t in terms)))
        total = sum(int(t.split()[0]) for t in terms)
        count(1, a > 0, n, total)
        return total
    rows = []
    for line in text.split("## Boundary definitions")[0].splitlines():
        if line.startswith("| " + chr(92) + "("):
            domain, before, at, after = [c.strip() for c in line.strip("|").split("|")]
            rows.append([domain, [cell(t) for t in before.split(" → ")], cell(at), cell(after)])
    match(rows, [
        [r"\(0<S<S_0\)", [4], 8, 4],
        [r"\(S_0\le S\le S_2\)", [4], 4, 4],
        [r"\(S_2<S<S_x\)", [2, 6, 4], 4, 4],
        [r"\(S_x\le S<S_B\)", [2], 6, 4],
        [r"\(S=S_B\)", [2], 10, 4],
        [r"\(S_B<S<1\)", [2, 6, 4], 8, 4],
    ], "Equal-importance regimes")
    return rows


def verify():
    doc = "results/milestone-8-9-case-reconciliation.md"
    equal = "results/milestone-4-complete.md"
    paper = "results/milestone-8-3-master-theorem.md"
    paths = [doc, equal, paper, "experiments/check_m8_9_reconciliation.py",
             "results/milestone-8-4-coverage-audit.md", "results/milestone-8-5-selection-audit.md",
             "results/milestone-8-6-disappearance-audit.md", "results/milestone-8-7-isolation-audit.md",
             "results/milestone-8-8-exact-decision-audit.md", "results/established-case-reconciliation.md"]
    accepted = [f"milestone-8-{k}-{job}-v{2 if job == 'escape' else 1}"
                for k, jobs in AUDITS.items() for job in jobs]
    sources = ["milestone-8-2-dependencies-v1", "milestone-8-3-assembly-v1", *accepted,
               "milestone-8-9-fixed-v1", "milestone-8-9-rays-v1"]
    with stage("source-bindings"):
        reject(check_escape, [ESCAPE.replace("v2", "v1")])
        reject(check_escape, [ESCAPE, ESCAPE.replace("v2", "v1")])
        match(dependencies.snapshot(), cert(sources[0]), "Register and frozen evidence")
        files = set()
        for k, name in enumerate(sources):
            hashes = cert(name)["source_sha256"]
            match(pins([], hashes), hashes, name)
            if name in accepted:
                files.update(hashes)
            emit("verified-receipt", completed=k+1, total=len(sources))
        check_escape(files)
    with stage("bounds-and-families"):
        rec = cert("milestone-8-7-count-v1")
        check_escape(rec["source_sha256"])
        match([len(r["cases"]) for r in cert("milestone-8-7-escape-v2")["charts"]],
              [4, 4, 1], "Leading forms")
        charts = rec["charts"]
        reject(products, [dict(charts[0], assignments=2), *charts[1:]])
        reject(products, [charts[0], dict(charts[1], lifts=2), charts[2]])
        n = products(charts)
        match((n, rec["off_axis_orbits"], rec["physical_bound"]), (640, 640, 1284), "Cap")
        count(1, True, n, rec["physical_bound"])
        reject(count, 1, False, n+1, 2*(n+1))
        source = (ROOT / equal).read_text(encoding="utf8")
        reject(diagram, source.replace("2 symmetric + 4 asymmetric + 4 axes", "2 symmetric + 4 axes"))
        reject(diagram, source.replace("6 tied", "4 asymmetric"))
        rows = diagram(source)
        old = (ROOT / paper).read_text(encoding="utf8")
        new = (ROOT / doc).read_text(encoding="utf8")
        for token in (r"\le 9184", "4592 off-axis", r"C=\lambda_c(S,I)\in[0,A]"):
            match(token in old, True, "Master text " + token)
        for token in (r"n(p)\le640", r"\le1284", r"0\le C(S,I)<A", r"(j-q)v/2",
                      "18017/1048576", "escape-v2.json", "list length 640"):
            match(token in new, True, "Addendum " + token)
        for link in re.findall(r"\]\(([^)]+)\)", new):
            match(((ROOT / doc).parent / link).is_file(), True, link)
    return dict(scope="Receipt integrity, equal-importance table and statement consistency",
                audited_receipts=len(accepted), distinct_audit_inputs=len(files),
                equal_importance_counts=rows, off_axis_limit=n, physical_limit=2*(n+2),
                negative_controls=7, source_sha256=pins(sources, paths))


if __name__ == "__main__":
    run("reconciliation", verify)
