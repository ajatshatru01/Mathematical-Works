"""Full penalty rays for one feasible MAIS family compared with the two best axis values."""
from pathlib import Path
import hashlib
import json
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
import sympy as sp
import z3
from progress_log import stage,emit
from exact_event_cells import atom,both,exists
from exact_graph_cells_v2 import decompose, fiber_summary
from critical_minimizer_graph import Classification
from disappearance_selector import real_input,algebraic_text,read_value
from threshold_cells import rational as R
from check_m8_8_lifting import reconstruct,check,reject
import check_m8_4_coverage as raw

REPORT = ROOT/"certificates/milestone-8-8-rays-v1.json"
Q = sp.Rational
i,ell,r = sp.symbols("importance penalty scale")
s = Q(1,2)
v = Q(5,48)


def loss():
    # Weights (+sqrt(r),-sqrt(r)), biases r/2. The normalized
    # preactivation is X-Y+1/2, with fixed common corner signs.
    u,H,P = raw.scalar()
    F = s*H["++"].subs(u,raw.b)+s*(P["++"].subs(u,raw.b)-P["-+"].subs(u,raw.b-raw.t))/raw.t
    single = sp.cancel(F.subs({raw.a:r,raw.t:r,raw.b:r/2,raw.S:s}))
    check(single==sp.expand(Q(1,6)-Q(353,768)*r+Q(343,768)*r**2))
    return single


def one_ray(single,arg):
    importance = real_input(arg)[1]
    zero,one,two = R(0),R(1),R(2)
    axis = (i if importance<=one else sp.S.One)*v
    A = min(importance,one)*R(v)
    D = (one+importance)/R(6)-A
    B = (one+importance)*R(Q(353,768))
    G = (one+importance)*R(Q(343,768))
    check(D>zero and B>zero and G>zero)
    cut = max(zero,(B**2/(R(4)*D)-G)/two)
    check(cut<R(v) and (cut>zero)==(arg!="1/2"))
    # The prefix is fixed before lifting. Choose the correct axis from
    # both physical branches and verify it against the production predicate.
    model = Classification()
    common = both(model.domain(s,i,ell),model.axis(axis,s,i))
    gap = (1+i)*single+2*ell*r*r-axis
    strict = both(common,exists((r,),both(atom(r,">"),atom(gap,"<"))))
    ties = both(common,atom(r,">"),atom(gap))
    yes = decompose(strict,(i,ell),(importance,))
    eq = decompose(ties,(i,ell,r),(importance,))
    reconstruct(yes)
    reconstruct(eq)
    def compare(rows,endpoint,inclusive=False):
        for row in rows:
            n,level = map(read_value,row["sample"])
            check(n==importance)
            check(row["truth"]==bool(level>zero and (level<=endpoint if inclusive else level<endpoint)))
        check(any(row["section_flags"][0] and read_value(row["sample"][1])==endpoint for row in rows))
    compare(yes["cells"],cut)
    reject(compare,yes["cells"],cut+one)
    if cut>zero:
        reject(compare,yes["cells"],cut,True)
    shape = []
    for part in fiber_summary(eq,1):
        indices = part["base_root_indices"]
        rows = [row for row in eq["cells"] if row["root_cell_indices"][:1]==indices]
        level = read_value(rows[0]["sample"][1])
        count = 0 if level<=zero or level>cut else (1 if level==cut else 2)
        check(part["count"]==count and part["dimension"]==(0 if count else -1))
        if count==1:
            check(rows[0]["section_flags"][0])
        for row in rows:
            n,p,t = map(read_value,row["sample"])
            check(n==importance and p==level)
            check(row["truth"]==bool(p>zero and t>zero and D-B*t+(G+two*p)*t**2==zero))
            if count==1 and row["truth"]:
                check(t==two*D/B)
                shape.append(algebraic_text(t))
    check(len(shape)==int(cut>zero))
    return dict(importance=arg,cut=algebraic_text(cut),double_root=shape,
                strict_cells=len(yes["cells"]),equality_cells=len(eq["cells"]))


def run():
    if not __debug__ or z3.get_param("algebraic.zero_accuracy")!="0" or z3.get_param("pp.decimal")!="false":
        raise RuntimeError("Use exact settings")
    os.environ.update(MAIS_RESULTANT_CACHE="",MAIS_PROJECTION_CACHE="",
                      MAIS_RESULTANT_BACKEND="flint",MAIS_DETERMINANT_BACKEND="flint")
    with stage("conditional-physical-loss"):
        single = loss()
    inputs = ["1/2","9/10","10/9","1","[[10,0,-9],2]","[[9,0,-10],2]"]
    records = []
    for index,arg in enumerate(inputs,1):
        with stage("scale-comparison",importance=arg):
            records.append(one_ray(single,arg))
            emit("full-family-ray",completed=index,total=len(inputs),importance=arg)
    for j in (1,4):
        a,b = records[j:j+2]
        check(real_input(a["cut"])[1]*real_input(b["importance"])[1]==real_input(b["cut"])[1])
        check(real_input(a["double_root"][0])[1]==real_input(b["double_root"][0])[1])
    check(records[3]["cut"]=="1291/90112")
    names = ["experiments/"+Path(__file__).name,"experiments/check_m8_4_coverage.py",
             "experiments/check_m8_8_lifting.py","solver/critical_minimizer_graph.py",
             "solver/exact_graph_cells_v2.py","certificates/milestone-8-8-arithmetic-v1.json"]
    return dict(scope="Restricted equal-magnitude trial family and axes only. No global endpoint claim.",
                S=str(s),F=str(single),rays=records,negative_controls=11,
                source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    check(data==json.loads(REPORT.read_bytes()))
    print("Verified six restricted family comparisons on full positive penalty rays")
