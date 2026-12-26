"""Focused replay of sign reduction inputs. Run through solver/run_instrumented.py."""
import hashlib
import json
import sys
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "solver"))
from progress_log import emit, stage
import check_positive_residual as pos
from check_opposite_global_bias_sign import verify as verify_bias
from check_m8_2_identities import main as verify_barrier


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("reject-invalid-Bernstein-claim"):
        try:
            pos.cover([pos.sp.Poly(-1, *pos.axes)], [pos.unit]*3)
        except ValueError as error:
            if "Unresolved box" not in str(error):
                raise
        else:
            raise RuntimeError("Negative polynomial accepted as strictly positive")
    with stage("barrier-and-bias"):
        verify_barrier()
        verify_bias()
    results = {}
    for label, coupled, endpts in [("lower", False, (0, pos.Q(4,5))),
                                    ("upper", True, (pos.Q(4,5), 1))]:
        rows = []
        def record(alpha, beta, code, count, **kwargs):
            rows.append([str(alpha), str(beta), code, count])
            emit("residual-case", band=label, completed=len(rows), total=8, row=rows[-1])
            print(json.dumps(dict(band=label, row=rows[-1])), flush=True)
        with stage("positive-sign-"+label, total=8), patch.object(pos, "print", record, create=True):
            pos.verify(tuple(map(pos.Q, endpts)), coupled=coupled)
        keys = {(i,j,k) for i,j,k,n in rows if n > 0}
        if len(rows) != 8 or keys != {(i,j,k) for i,j in (("1","x"),("x","1"))
                                      for k in ("-+-+", "-+--", "++-+", "++--")}:
            raise ValueError("Incomplete band")
        results[label] = rows
    names = [Path(__file__).name, "check_positive_residual.py", "check_symmetric_threshold_band.py",
             "integer_bernstein_cover.py", "check_opposite_global_bias_sign.py",
             "check_m8_2_identities.py", "check_intermediate_disappearance.py",
             "check_equal_importance_restricted_crossing.py", "algebraic_candidates.py"]
    paths = ["experiments/"+n for n in names] + ["algebraic/unified_loss.py"]
    return dict(scope="Residual sign covers and scalar identity replay only", bands=results,
                source_sha256={n: hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in paths})


if __name__ == "__main__":
    data = replay()
    path = ROOT / "certificates/milestone-8-5-reductions-v1.json"
    if sys.argv[1:] == ["--write-new"]:
        with path.open("x", encoding="utf8", newline="\n") as out:
            json.dump(data, out, indent=2)
            out.write("\n")
    if data != json.loads(path.read_text(encoding="utf8")):
        raise ValueError("Replay differs from the recorded cover")
    print("Verified 16 sign cases and bias identities")
