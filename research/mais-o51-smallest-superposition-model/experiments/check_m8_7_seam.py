"""Replay the singular seam witness without regenerating or replacing its inputs."""
import hashlib
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
from progress_log import emit, stage
import audit_singular_winner as audit
from singular_interior_guard import guard

REPORT = ROOT/"certificates/milestone-8-7-seam-v1.json"


def check(data,reference):
    if data!=reference:
        raise ValueError("Unexpected singular result")


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    reference = json.loads((ROOT/"certificates/singular-interface-winner-v1.json").read_bytes())
    for change in ({"orbits":2},{"physical_nullity":0},{"configurations":4}):
        try:
            check({**reference,**change},reference)
        except ValueError:
            continue
        raise RuntimeError("Corrupt witness accepted")
    replay = audit.replay
    counts = {}
    def counted(key,*args):
        leaves = replay(key,*args)
        counts[str(key)] = leaves
        emit("seam-cover",completed=len(counts),total=6,leaves=leaves,chart=str(key))
        return leaves
    with stage("singular-proof-replay"), patch.object(audit,"replay",counted):
        result = audit.run()
        # The original proof stores tuple chart keys as JSON arrays.
        check(json.loads(json.dumps(result)),reference)
        check((result["orbits"],result["configurations"],result["physical_nullity"],
               result["displaced_loss_rejected"],len(counts)),(1,2,1,True,6))
    prior = json.loads((ROOT/"certificates/singular-interior-guard-v2.json").read_bytes())
    guards = []
    for code in ("++--","++-+"):
        with stage("strict-interior-guard",chart=code):
            guards.append(guard(code))
            emit("checked-guard",completed=len(guards),total=2,chart=code)
    check(guards,prior["rows"])
    names = ["experiments/"+n+".py" for n in (
        Path(__file__).stem,"audit_singular_winner","singular_interior_guard","singular_global",
        "singular_witness","integer_bernstein_cover","check_unequal_internal_exchange",
        "check_unequal_parameter_rectangle")]
    names += ["experiments/output/"+n+".json" for n in
              ("singular-root-4-5","singular-gap-cover-v1","singular-tube-v1")]
    names += ["algebraic/unified_loss.py","certificates/singular-interface-winner-v1.json",
              "certificates/singular-interior-guard-v2.json","results/singular-interface-winner.md"]
    return dict(scope="One singular global winner and the two local strict-interior guards",
                precision_bits=audit.ctx.prec,leaves=counts,orbits=1,configurations=2,nullity=1,
                guard_radii={row["code"]:row["radius"] for row in guards},
                displaced_loss_rejected=True,receipt_controls=3,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    check(data,json.loads(REPORT.read_bytes()))
    print("Verified singular witness and local guards")
