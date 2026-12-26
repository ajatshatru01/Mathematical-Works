"""M8.8. Test algebraic I/O, exact signs, bounded enumeration and controlled UNKNOWN."""
from pathlib import Path
import hashlib
import json
import os
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
import sympy as sp
import z3
from progress_log import stage,emit
from threshold_cells import rational as R
from disappearance_selector import real_input,read_value,algebraic_text
from exact_root_input import decode,encode,resolve
from critical_value_selector import number,polynomial
from algebraic_fiber_v2 import geometry
import exact_real_decision as decision
import mais_classify_v3 as entry

REPORT = ROOT/"certificates/milestone-8-8-arithmetic-v1.json"
Q = sp.Rational


def check(cond):
    if not cond:
        raise ValueError("Incorrect arithmetic or classification")


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("Invalid claim accepted")


def inputs():
    for bad in ("[[1,0,-2],0]","[[1,0,-2],3]","[[1,0,1],1]","[[0,1,2],1]",
                "[[1,0,-2],true]","[[1,0,-2.0],1]"):
        reject(real_input,bad)
    # Four distinct real roots, all double. Distinguish ordering from multiplicity.
    a,b = R(2).root(2),R(3).root(2)
    roots = [R(0)-a-b,a-b,b-a,b+a]
    for n,want in enumerate(roots,1):
        text = json.dumps([[1,0,-20,0,102,0,-20,0,1],n])
        expr,value = real_input(text)
        check(expr is None and value==want)
        for r in (value,value**2, R(1)/value, value+R(Q(1,10**60))):
            check(real_input(algebraic_text(r))[1]==r and read_value(r.sexpr())==r)
            check(z3.is_true(z3.simplify(number(r)==number(read_value(r.sexpr())))))
    # An input beyond the default CPython decimal-string limit.
    huge = "1"+"0"*5000
    sym,val = real_input("1/"+huge)
    check(sym==Q(1,10**5000) and val*R(10**5000)==R(1))
    check(algebraic_text(val)=="1/"+huge)
    check((b-a-R(Q(1,10**100)))>R(0))
    check(((a+b)**4-R(10)*(a+b)**2+R(1)).is_zero())
    check(((a+b)**4-R(10)*(a+b)**2+R(1)+R(Q(1,10**100))).sign()==1)


def boxes():
    x,y = sp.symbols("x y")
    eq = [encode(sp.Poly(p,x,y)) for p in ((x*x-2)**2,y-x)]
    spec = dict(equations=eq,box=[["1","2"],["1","2"]],coordinate=1)
    selected,witness = resolve(spec)
    check(real_input(selected)[1]==R(2).root(2) and witness["geometry"]["count"]==1)
    reject(resolve,dict(spec,box=[["-2","2"]]*2))
    reject(resolve,dict(spec,box=[["1","2"],["0","1"]]))
    reject(resolve,dict(spec,equations=eq[:1]))
    reject(resolve,dict(spec,coordinate=2))
    reject(decode,dict(eq[0],terms=eq[0]["terms"]*2))
    reject(decode,dict(eq[0],terms=[[[-1,0],"1"]]))
    reject(decode,dict(eq[0],variables=["x","x"]))
    return selected


class Unknown:
    def add(self,*args):
        pass
    def check(self):
        return z3.unknown
    def reason_unknown(self):
        return "controlled test, real CAD follows"


def fallback():
    x,y = z3.Reals("shape_x shape_y")
    s,t = sp.symbols("s t")
    root = z3.simplify(z3.Sqrt(2))
    p = sp.Poly((s-1)**2*(s+2)+Q(3,5)*t*t,s,t)
    expr = polynomial(p,{s:x,t:y})
    check(z3.is_true(z3.simplify(z3.substitute(expr,(x,root),(y,root))==
                     (root-1)**2*(root+2)+z3.RealVal("6/5"))))
    rows = [
        ([x*x==root,x>0],True),
        ([x*x+root==0],False),
        ([x*y==0,x>0,y!=0],False),
        ([x*x==2,x>0,x!=root],False),
        ([y==x*x,x>0,x<1],True),
        ([root*root==2],True),
        ([root<1],False)]
    for n,(tests,want) in enumerate(rows,1):
        with stage("controlled-unknown",case=n):
            direct = decision.decide(tests,{})
            with patch.object(decision.z3,"SolverFor",return_value=Unknown()):
                result = decision.decide(tests,{})
            check((direct is not None)==(result is not None)==want)
            if want:
                check(z3.is_true(result.eval(z3.And(*tests))))
        emit("fallback-checked",completed=n,total=len(rows))
    with patch.object(decision.z3,"SolverFor",return_value=Unknown()):
        # Partial enumeration uses a tuple block, then CAD restarts on the full fiber.
        finite = geometry([x*x==2,y*y==2,x+y==0],(x,y),1)
        check(finite["count"]==2 and finite["method"]=="exact CAD")
        check(sorted(read_value(row[0]) for row in finite["points"])==
              [R(0)-R(2).root(2),R(2).root(2)])
        curve = geometry([y==x*x,x>=0,x<=1],(x,y),0)
        check(curve["count"]=="continuum" and curve["dimension"]==1 and not curve["points"])
    return len(rows)


def dispatch():
    # A rejected proposal must go back through the actual exact point route.
    original = entry.previous_point
    log = []
    def controlled(args,cp,mode):
        log.append(mode)
        if mode=="certificate":
            raise ArithmeticError("deliberate proposal failure")
        return original(args,cp,mode)
    with patch.object(entry,"previous_point",controlled):
        reject(entry.point,["0","1","1"],None)
        reject(entry.point,["1/2","0","1"],None)
        reject(entry.point,["1/2","1","0"],None)
        check(not log)
        data = entry.point(["1/2","1","5/48"],None)
        check(log==["certificate","inverse"])
        check(data["configurations"]==4 and read_value(data["minimum_loss"])==R(Q(5,48)))
        log.clear()
        data = entry.point(["1/2","[[2,0,-1],2]","1"],None)
        check(log==["inverse"] and data["configurations"]==2)
        check(read_value(data["minimum_loss"])==R(Q(5,96))*R(2).root(2))


def run():
    if not __debug__ or sys.get_int_max_str_digits()!=0:
        raise RuntimeError("Use -X int_max_str_digits=0 with assertions on")
    os.environ.update(MAIS_RESULTANT_CACHE="",MAIS_PROJECTION_CACHE="",
                      MAIS_RESULTANT_BACKEND="flint",MAIS_DETERMINANT_BACKEND="flint")
    options = {name:z3.get_param(name) for name in ("algebraic.zero_accuracy","pp.decimal")}
    check(options=={"algebraic.zero_accuracy":"0","pp.decimal":"false"})
    with stage("algebraic-order-and-roundtrip"):
        inputs()
    with stage("root-box-checks"):
        selected = boxes()
    with stage("QF-and-CAD"):
        count = fallback()
    with stage("point-dispatch"):
        dispatch()
    names = ["experiments/"+Path(__file__).name,"certificates/milestone-8-8-lifting-v1.json",
             "certificates/milestone-8-7-count-v1.json","results/milestone-8-7-isolation-audit.md",
             "results/end-to-end-completeness-audit.md","results/milestone-8-6-disappearance-audit.md"]
    names += ["solver/"+name+".py" for name in ("threshold_cells","critical_value_selector",
              "exact_real_decision","algebraic_fiber_v2","exact_root_input","disappearance_selector",
              "mais_exact_v3","mais_classify","mais_classify_v3","inverse_critical_selector_v2")]
    return dict(scope="Input representation, exact signs, fallback and dispatch tests",
                settings=options,repeated_roots=4,large_denominator_digits=5001,
                selected_box_root=selected,decision_pairs=count,invalid_inputs_rejected=16,
                source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    check(data==json.loads(REPORT.read_bytes()))
    print("Verified input, root boxes, precise signs, controlled UNKNOWN and dispatch")
