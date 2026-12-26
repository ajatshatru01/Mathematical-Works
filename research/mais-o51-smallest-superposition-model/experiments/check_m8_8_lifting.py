"""M8.8. Verify exact sections, specialization and quantified truth with explicit oracles."""
import hashlib
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
import sympy as sp
import z3
import threshold_cells as cad
from threshold_cells import rational as R
from disappearance_selector import read_value, real_input, algebraic_text
from exact_event_cells import atom, both, either, negate, exists, forall, solve
from exact_graph_cells_v2 import decompose, fiber_summary
from exact_root_input import encode,decode
from progress_log import stage,emit

REPORT = ROOT/"certificates/milestone-8-8-lifting-v1.json"
x,z,v,t = sp.symbols("x z v t")
Q = sp.Rational


def check(ok):
    if not ok:
        raise ValueError("Inconsistent cell or value")


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("False claim accepted")


def verify_stack(stack,expected):
    check([i for i,_,_ in stack]==list(range(1+2*len(expected))))
    check([sec for _,_,sec in stack]==[bool(i%2) for i in range(len(stack))])
    check([n for _,n,sec in stack if sec]==expected)
    check(all(a[1]<b[1] for a,b in zip(stack,stack[1:])))
    for _,a,_ in stack:
        check(read_value(a.sexpr())==a)
        check(real_input(algebraic_text(a))[1]==a)


def specializations():
    sqrt2 = R(2).root(2)
    zero,one = R(0),R(1)
    # (x^2-2) vanishes exactly at an irrational prefix. Constant and
    # identically zero fibers contribute no cuts even beside a live factor.
    order = (x,z,t)
    poly = (x**2-2)*t**4+z*(t**2-2)
    no_cuts = cad.cells([poly,poly+1],order,(sqrt2,zero))
    verify_stack(no_cuts,[])
    reject(verify_stack,no_cuts,[zero])
    drop = cad.cells([poly,t-x,(t-x)**2],order,(sqrt2,one))
    verify_stack(drop,[zero-sqrt2,sqrt2])
    reject(verify_stack,drop,[zero-sqrt2,sqrt2,sqrt2])
    for p in (sqrt2,zero-sqrt2):
        root = R(2).root(4)
        expected = [zero-root,root] if p>zero else []
        verify_stack(cad.cells([t**2-x],(x,t),(p,)),expected)
    tiny = Q(1,10**60)
    near = cad.cells([t*t-2,(t-tiny)**2-2],(t,),())
    verify_stack(near,[zero-sqrt2,zero-sqrt2+R(tiny),sqrt2,sqrt2+R(tiny)])
    check(near[2][1].is_rational() and near[6][1].is_rational())
    reject(verify_stack,near,[zero-sqrt2,sqrt2])
    # Specialize the actual two zero-resultant tests on a nontrivial parent.
    for n in (Q(7,8),Q(1),Q(9,8),Q(15,8),Q(2),Q(17,8)):
        parent = (zero,zero,R(n))
        for polys,roots in [([(t-1)*(t-2)+x,(t-1)*(t-v)+z],{1,2,n}),
                            ([(t-1)**2*(t-v)+x*t+z],{1,n})]:
            verify_stack(cad.cells(polys,(x,z,v,t),parent),[R(m) for m in sorted(roots)])
    return 17


def audit_cells(bundle,oracle):
    count = 0
    fixed = len(bundle["fixed_prefix"])
    for row in bundle["cells"]:
        sample = tuple(map(read_value,row["sample"]))
        check(len(sample)==len(bundle["free_variables"]))
        check(row["dimension"]==sum(not bit for bit in row["section_flags"]))
        check([bool(i%2) for i in row["root_cell_indices"]]==row["section_flags"])
        check(len(row["section_flags"])==len(sample)-fixed)
        check(row["truth"]==bool(oracle(*sample)))
        count+=1
    return count


def reconstruct(bundle):
    # Recreate every free-cell index, flag and sample from the serialized tower.
    graph = json.loads(json.dumps(bundle))
    order = tuple(sp.Symbol(n) for n in graph["variable_order"])
    fixed = tuple(map(read_value,graph["fixed_prefix"]))
    levels = []
    for i,level in enumerate(graph["projection_levels"]):
        data = []
        for obj in level:
            p = decode(obj)
            check(p.gens==order[:i+1] and encode(p)==obj)
            data.append(p.as_expr())
        levels.append(data)
    check(len(order)==len(levels))
    def visit(point,path,bits):
        i = len(point)
        if i==len(graph["free_variables"]):
            yield path,bits,point
            return
        for j,n,sec in cad.cells(levels[i],order[:i+1],point):
            yield from visit(point+(n,),path+[j],bits+[sec])
    for (path,bits,point),row in zip(visit(fixed,[],[]),graph["cells"],strict=True):
        check(path==row["root_cell_indices"] and bits==row["section_flags"])
        check(point==tuple(map(read_value,row["sample"])))


def fibers():
    flags = []
    # Under x=z=0 the first constraint vanishes on a whole v-line.
    # With x!=0 its solution t=-z/x is a section. For x=0,z!=0 it is empty.
    formula = both(atom(x*t+z),atom(t*t-v,">="))
    zero = R(0)
    for a,b in ((zero,zero),(zero,R(1)),(R(2).root(2),R(-1))):
        bundle = decompose(formula,(x,z,v,t),(a,b))
        audit_cells(bundle,lambda p,r,u,y:p*y+r==zero and y*y>=u)
        reconstruct(bundle)
        rows = bundle["cells"]
        for part in fiber_summary(bundle,1):
            idx = part["base_root_indices"]
            example = next(row for row in rows if row["root_cell_indices"][:1]==idx)
            level = read_value(example["sample"][2])
            target = ("continuum",1) if a==zero and b==zero else (
                      (1,0) if a!=zero and (b/a)**2>=level else (0,-1))
            check((part["count"],part["dimension"])==target)
        flags.append(len(rows))
    # Two labels merge and split at x=0. Without the cut x-3/2 a
    # truth-preserving cell could miss the extra reporting boundary.
    bundle = decompose(atom((t-x)**2*(t+x)),(x,t),cuts=(2*x-3,))
    audit_cells(bundle,lambda p,y:y==p or y==R(0)-p)
    reconstruct(bundle)
    values = [read_value(row["sample"][0]) for row in bundle["cells"] if row["section_flags"][0]]
    check(zero in values and R(Q(3,2)) in values)
    sums = fiber_summary(bundle,1)
    check(sorted(row["count"] for row in sums)==[1]+[2]*(len(sums)-1))
    damaged = json.loads(json.dumps(bundle))
    damaged["cells"][0]["root_cell_indices"][-1]+=1
    reject(reconstruct,damaged)
    reject(fiber_summary,bundle,3)
    return flags+[len(bundle["cells"])]


def quantified():
    zero,one = R(0),R(1)
    # Truth predicates on the complete real x-line. The cuts are generated
    # by the solver, not supplied from the expected answers.
    cases = [
      ("degree-loss",exists((t,),atom(x*t-1)),lambda p:p!=zero,[zero]),
      ("nullification",forall((t,),atom(x*t)),lambda p:p==zero,[zero]),
      ("repeated",exists((t,),atom((t*t-x)**2)),lambda p:p>=zero,[zero]),
      ("forall-exists",forall((z,),exists((t,),atom(t*t-z*z-x))),lambda p:p>=zero,[zero]),
      ("exists-forall",exists((t,),forall((z,),atom(t*t-z*z-x))),lambda p:False,[]),
      ("negated",negate(forall((t,),atom(t*t+x,">"))),lambda p:p<=zero,[zero]),
      ("eliminate",exists((t,),both(atom(2*t-x),atom(t-1,"<"))),lambda p:p<R(2),[R(2)]),
      ("paired",exists((t,),both(atom(2*t-x,">="),atom(x-2*t,">="),atom(t,"!="))),
       lambda p:p!=zero,[zero]),
      ("empty-disjunction",either(),lambda p:False,[]),
      ("empty-conjunction",both(),lambda p:True,[]),
      ("negated-switch",negate(exists((z,),forall((t,),atom(t*t+(z-x)**2+x,">=")))),
       lambda p:False,[]),
      ("three-blocks",exists((v,),both(atom(v*v-x),forall((z,),exists((t,),atom(t*t-z*z-v))))),
       lambda p:p>=zero,[zero]),
      ("early",either(atom(x,">"),forall((t,),atom(t*t+x+1,">"))),
       lambda p:p >zero-one,[zero-one]),
      ("strict-endpoints",exists((t,),both(atom(t*t-1),atom(t-x,">"),atom(x+1,">="))),
       lambda p:zero-one<=p<one,[zero-one,one])]
    counts = {}
    for i,(label,formula,oracle,boundaries) in enumerate(cases,1):
        with stage("quantifier-case",label=label):
            graph = decompose(formula,(x,))
            counts[label] = audit_cells(graph,oracle)
            reconstruct(graph)
            sections = [read_value(row["sample"][0]) for row in graph["cells"] if row["section_flags"][0]]
            check(all(r in sections for r in boundaries))
            old = list(solve(formula,(x,)))
            check(len(old)==counts[label])
            check(all(row["truth"]==bool(oracle(read_value(row["sample"][0]))) for row in old))
            if i==4:
                reject(audit_cells,graph,lambda p:False)
        emit("quantifiers-checked",completed=i,total=len(cases))
    return counts


def run():
    if not __debug__ or z3.get_param("algebraic.zero_accuracy")!="0" or z3.get_param("pp.decimal")!="false":
        raise RuntimeError("Exact arithmetic and assertions required")
    os.environ.update(MAIS_RESULTANT_CACHE="",MAIS_PROJECTION_CACHE="",
                      MAIS_RESULTANT_BACKEND="flint",MAIS_DETERMINANT_BACKEND="flint")
    with stage("freshness-controls"):
        reject(decompose,exists((t,),forall((t,),atom(t))))
        reject(decompose,both(atom(t),exists((t,),atom(t))))
        reject(decompose,exists((t,),atom(t)),(t,))
        reject(decompose,atom(x),(x,x))
        reject(decompose,atom(x),(x,),(),(t,))
        reject(decompose,atom(t),(x,))
        reject(decompose,atom(t),(t,),(R(1),R(2)))
    with stage("exact-root-specialization"):
        stacks = specializations()
    with stage("whole-fibers"):
        counts = fibers()
    with stage("decision-semantics"):
        quant = quantified()
    paths = ["experiments/"+Path(__file__).name,"certificates/milestone-8-8-projection-v1.json"]
    paths += ["solver/"+p+".py" for p in ("exact_event_cells","exact_graph_cells_v2","threshold_cells",
              "exact_root_input","disappearance_selector","exact_classification_query",
              "critical_graph_events","critical_graph_ray","complete_exact_ray_v4")]
    return dict(scope="Exact roots, fixed prefixes, free cells, serialization and truth",
                stacks=stacks,free_cells=counts,quantified_cases=quant,negative_controls=13,
                source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    check(data==json.loads(REPORT.read_bytes()))
    print("Verified 17 root stacks, four free graphs and 14 truth oracles")
