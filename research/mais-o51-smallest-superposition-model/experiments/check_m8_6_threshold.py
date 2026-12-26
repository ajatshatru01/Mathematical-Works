"""M8.6. Exact identities, participation guard, complete reduced rays and a positive endpoint."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"solver"))
import sympy as sp
from progress_log import stage, emit
from threshold_cells import rational
from disappearance_selector import real_input, read_value, run as select
from axis_ray_reduction import applicable
from complete_exact_ray_v4 import run as ray
from mais_classify_v3 import point
import check_m8_4_coverage as raw

Q = sp.Rational
REPORT = ROOT/"certificates/milestone-8-6-threshold-v1.json"


def require(cond, message):
    if not cond:
        raise ValueError(message)


def equal(left, right):
    require(sp.cancel(left-right) == 0, "Polynomial mismatch")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("False claim accepted")


def identities():
    a,c,j,t,y,x,u,r,k,b,z,p,h = sp.symbols("a c j t y x u r k b z p h")
    tail = (1-a)**2+j*(1-c)**2+2*j*a*c
    reject(equal, tail, j+(1-a-j*c)**2)
    equal(tail, j+(1-a-j*c)**2+j*(1-j)*c*c)
    # Sum of two squared errors for paired active predictions separated by y.
    equal((x-u)**2+(x-u-y)**2, 2*(x-u-y/2)**2+y*y/2)
    split = sp.sqrt(2)/6
    mass = sp.integrate(x*x,(x,0,split))+(1-split)/18
    equal(mass/3,(1-sp.sqrt(2)/9)/54)
    reject(equal, mass/3, (1-sp.sqrt(2)/9)/18)
    # Fixed shape, debt k, squared prediction moment r, cross moment b.
    equal(4*t*t*((b*b/k-r)/2-(-k+2*t*b-t*t*r)/(2*t*t)),
          2*(b*t-k)**2/k)
    equal((z+2*p*t*t-h-2*p*u*u)+(h+2*k*u*u-z-2*k*t*t),
          2*(k-p)*(u*u-t*t))
    # Compute the actual clipped trial via conditional antiderivatives from 8.4.
    shift,H,P = raw.scalar()
    S,q,v = raw.S,raw.q,raw.v
    upper,lower = q/2,-S/2
    single = S*H["++"].subs(shift,upper)+2*q*(P["++"].subs(shift,upper)
              -P["-+"].subs(shift,lower))
    saving = q*S**4*(Q(1,3)+q/4)
    equal(2*single.subs(raw.a,Q(1,2)), v-saving/2)
    reject(equal,2*single.subs(raw.a,Q(1,2)),v-saving)
    # Strict gap to A from the paired estimate at a limiting optimal axis.
    beta = q*q*(1-sp.sqrt(2)/9)/54
    equal((j*v*2*t*t/a-4*beta*t*t)/(2*t*t),j*v/a-2*beta)


def axis_result(data, feature):
    require(data["disappearance_threshold"] == "0", "Wrong threshold")
    rows = data["ordered_ray"]
    require(len(rows)>0 and rows[0]["penalty_cell"]["lower"]=="0" and
            rows[-1]["penalty_cell"]["upper"]=="+infinity","Incomplete ray")
    for row in rows:
        phase = row["phase"]
        require(phase["configurations"]==phase["axis_configurations"]==2 and
                phase["nonaxis_orbits"]==0,"Wrong multiplicity")
        cell, = phase["winning_cells"]
        require(cell["kind"]=="axis" and cell["feature"]==feature,"Wrong feature")
        require(len(row["events"])==20 and not any(row["events"].values()), "Spurious event")


def boundaries():
    # At S=1/2, the SMALL bound is (18-2 sqrt(2))/405.
    exact = (rational(18)-rational(2)*rational(2).root(2))/rational(405)
    s = rational(Q(1,2))
    results = []
    for rev in (False,True):
        coeff = [405**2,-2*405*18,18**2-8]
        arg = json.dumps([coeff[::-1] if rev else coeff, 2 if rev else 1])
        i = real_input(arg)[1]
        require(i==(rational(1)/exact if rev else exact), "Algebraic input")
        for n in (-1,0,1):
            value = exact+rational(Q(n,10**9))
            test = rational(1)/value if rev else value
            require(applicable(s,test)==(n<=0),"Incorrect shortcut domain")
        with stage("whole-ray-bound-equality", swapped=rev):
            require(applicable(s,i),"Outside bounded ray test")
            report = ray("1/2",arg)
            reject(axis_result,dict(report,disappearance_threshold="1"),1+rev)
            axis_result(report,1+rev)
            reject(axis_result,report,2-rev)
            trial = point(["1/2",arg,"1/1000000"],None,"inverse")
            require(trial["disappearance_threshold"]=="0" and trial["configurations"]==2
                    and read_value(trial["minimum_loss"])==rational(Q(5,48))*
                    (rational(1) if rev else exact),"Point/ray disagreement")
            results.append(dict(importance=json.loads(arg),feature=1+rev,
                                ray_cells=len(report["ordered_ray"]),events_per_cell=20))
    return results


def positive(row, multiplier):
    require(row["disappearance"]=="discontinuous" and row["threshold_configurations"]==4
            and row["finite_maximizer_count"]==2, "Wrong positive endpoint")
    data = row["threshold"]
    require(data["kind"]=="unique_real_root_value" and
            read_value(data.get("value_multiplier","1"))==rational(multiplier),"Wrong scale")
    lo,hi = map(Q,data["enclosure"])
    require((lo,hi)==tuple(Q(n,10**24) for n in
            (26911928841284326099348,26911928841284326099349)), "Incorrect enclosure")
    return [str(multiplier*x) for x in (lo,hi)]


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("physical-identities"):
        identities()
    tests = boundaries()
    enclosures = {}
    for n,(i,m) in enumerate([("9/10",Q(1)),("10/9",Q(10,9))],1):
        with stage("positive-threshold-replay",importance=i):
            row, = select("3/5",i,"threshold")
            reject(positive,dict(row,threshold_configurations=2),m)
            reject(positive,row,m+1)
            enclosures[i] = positive(row,m)
            emit("disappearance-checked",completed=n,total=2,importance=i)
    paths = ["experiments/"+Path(__file__).name,"experiments/check_m8_4_coverage.py",
             "experiments/check_unequal_three_fifths_threshold.py",
             "experiments/check_intermediate_disappearance.py",
             "experiments/check_symmetric_threshold_band.py","experiments/integer_bernstein_cover.py",
             "certificates/unequal-three-fifths-threshold.json",
             "results/milestone-8-3-master-theorem.md","results/milestone-8-5-selection-audit.md",
             "results/milestone-5-unequal-participation.md","results/milestone-5-finite-threshold.md"]
    paths += ["solver/"+name+".py" for name in ("axis_ray_reduction","disappearance_selector",
              "critical_graph_ray","complete_exact_ray_v4","classification_contract",
              "mais_classify_v3","mais_classify","exact_graph_cells_v2","threshold_cells")]
    return dict(scope="Identities, two SMALL equality rays, two orientations of the 3/5 certificate",
                bound_tests=6,axis_rays=tests,positive_enclosures=enclosures,negative_controls=11,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in paths})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    require(data==json.loads(REPORT.read_bytes()),"Threshold receipt mismatch")
    print("Verified threshold identities, equality rays and positive endpoints")
