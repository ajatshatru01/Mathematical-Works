"""Direct threshold witness and exact ray refinement controls for M8.6."""
from pathlib import Path
import sys
import json
import hashlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
import sympy as sp
from progress_log import stage
from classification_contract import annotate_boundaries, disappearance
from complete_exact_ray_v4 import merge
from exact_root_input import encode
from disappearance_selector import real_input
from threshold_cells import rational

Q = sp.Rational
REPORT = ROOT/"certificates/milestone-8-6-boundary-v1.json"


def check(ok):
    if not ok:
        raise ValueError("Boundary check failed")


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("False boundary accepted")


def trial(penalty):
    # Both physical corner codes are ++-+. Integrate the clipped region
    # directly by subtracting its affine error excess on the inactive triangle.
    x,y = sp.symbols("x y")
    s,j,t = Q(3,5),Q(9,10),Q(63,100)
    q = 1-s
    v = q/3-q*q/4
    losses = []
    for a,b in ((Q(81,100),Q(9,100)),(Q(49,100),Q(15,100))):
        check(0<b<t<a+b)
        prediction = a*x-t*y+b
        affine = v*((1-a)**2+t*t)+(q/2*(1-a+t)-b)**2
        gain = (x-prediction)**2-x*x
        reduction = s*q*sp.integrate(gain.subs(x,0),(y,b/t,1))
        reduction += q*q*sp.integrate(sp.integrate(gain,(x,0,(t*y-b)/a)),(y,b/t,1))
        losses.append(affine-reduction)
    margin = j*v-losses[0]-j*losses[1]-2*penalty*t*t
    check(margin>0 and (j-q)*v/2<penalty)
    check(margin==Q(372094489,252105000000))
    return dict(weights=["9/10","-7/10"],biases=["9/100","3/20"],S=str(s),I=str(j),
                penalty=str(penalty),losses=list(map(str,losses)),margin=str(margin),
                axis_limit_bound=str((j-q)*v/2))


def phase(index,axes,orbits):
    labels = [dict(kind="axis", feature=1,fiber_dimension=0)]*axes
    labels += [dict(kind="nonaxis",strong_feature=1,fiber_dimension=0,
                    physical_chambers=["++-+","++--"])]*orbits
    return dict(penalty_root_index=index,axis_configurations=2*axes,nonaxis_orbits=orbits,
                configurations=2*(axes+orbits),winning_cells=labels)


def bundle(poly,truth):
    l = sp.Symbol("level")
    return dict(fixed_prefix=[],variable_order=["level"],
                projection_levels=[[encode(sp.Poly(poly(l),l))]],
                cells=[dict(root_cell_indices=[i],truth=i in truth) for i in range(7)])


def refinement():
    # Positive graph cut at sqrt(2)/32. The event at 1/32 refines its left sector.
    graph = bundle(lambda l:l*(512*l*l-1),[])
    events = {"interface:7":bundle(lambda l:l*(1024*l*l-1),[4,5]),
              "coexistence":bundle(lambda l:l*(512*l*l-1),[5])}
    for co in (0,1):
        graphs = events if co else {**events,"coexistence":bundle(lambda l:l*(512*l*l-1),[])}
        phases = [phase(4,0,1),phase(5,1,co),phase(6,1,0)]
        rows = annotate_boundaries(merge(graph,phases,graphs))
        check([r["penalty_cell"]["kind"] for r in rows]==
              ["open_interval","point","open_interval","point","open_interval"])
        check([r["events"]["interface:7"] for r in rows]==[True,True,False,False,False])
        check([r["events"]["coexistence"] for r in rows]==[False]*3+[bool(co),False])
        check(not rows[1]["boundary_audit"]["multiplicity_change"])
        audit = rows[3]["boundary_audit"]
        check(audit["multiplicity_change"] and audit["label_change"])
        check([audit[k]["configurations"] for k in ("left","at","right")]==[2,2+2*co,2])
        level = disappearance(rows)
        check(real_input(level)[1]==rational(2).root(2)/rational(32))
        reject(disappearance,rows[:3])
        reject(disappearance,rows[:3]+rows[4:])
        reject(disappearance,rows[:4]+[{**rows[4],"phase":phase(6,1,1)}])
        reject(annotate_boundaries,rows[1:])
        reject(merge,graph,phases[1:],graphs)
    return level


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("rational-axis-gap"):
        reject(trial,Q(1,30))
        witness = trial(Q(1,40))
    with stage("exact-merged-boundary"):
        cut = refinement()
    names = ["experiments/"+Path(__file__).name,"certificates/milestone-8-6-predicates-v1.json",
             "solver/exact_root_input.py","solver/classification_contract.py",
             "solver/complete_exact_ray_v4.py","solver/disappearance_selector.py","solver/threshold_cells.py"]
    return dict(witness=witness,synthetic_cut=cut,synthetic_cases=2,negative_controls=11,
                source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    check(data==json.loads(REPORT.read_bytes()))
    print("Verified rational participation witness and synthetic ordered boundary tests")
