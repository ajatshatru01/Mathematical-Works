"""Audit threshold and physical event semantics on controlled exact relations."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"solver"))
import sympy as sp
import z3
from progress_log import stage, emit
from critical_minimizer_graph import Classification
from critical_graph_events import PhysicalEvents
from exact_event_cells import atom, both, either, prenex
from check_m8_5_selection import to_z3

Q,R = sp.Rational,z3.RealVal
S,I,A = Q(1,2),Q(1),Q(5,48)
C = Q(1,16)
REPORT = ROOT/"certificates/milestone-8-6-predicates-v1.json"


class WrongAnswer(ValueError):
    pass


def require(ok,what):
    if not ok:
        raise WrongAnswer(what)


def reject(fn,*args):
    try:
        fn(*args)
    except WrongAnswer:
        return
    raise RuntimeError("Invalid event conclusion accepted")


def reduce_exists(variables,body):
    """Distribute over top-level alternatives and solve conjunctive linear equalities.
    Nested quantifiers are kept intact. Prenex freshness prevents capture.
    """
    from exact_event_cells import Formula
    def replace(t,sub):
        k,a = t.kind,t.args
        if k=="atom":
            return atom(a[0].xreplace(sub),a[1])
        if k in ("exists","forall"):
            return Formula(k,(a[0],replace(a[1],sub)))
        return Formula(k,tuple(replace(y,sub) for y in a))
    def flat(items):
        for x in items:
            if x.kind=="and":
                yield from flat(x.args)
            else:
                yield x
    def branch(v,items):
        tests = list(flat(items))
        for i,item in enumerate(tests):
            if item.kind=="atom" and item.args[1]=="=":
                p = item.args[0]
                for x in v:
                    coeff = p.coeff(x)
                    if coeff.is_Rational and coeff and not (p-x*coeff).has(x):
                        rest = both(*(tests[:i]+tests[i+1:]))
                        return branch([y for y in v if y!=x],
                                      [replace(rest,{x:(x*coeff-p)/coeff})])
        if v:
            for i,item in enumerate(tests):
                if item.kind=="or":
                    return either(*(branch(v,tests[:i]+[child]+tests[i+1:]) for child in item.args))
        result = logic(both(*tests))
        return exists(v,result) if v else result
    return branch(variables,[body])


from exact_event_cells import exists, forall, negate, free_symbols, solve, Formula, simplify


def logic(node):
    # After substitution, each closed limit test can be decided separately.
    kind,xs = node.kind,node.args
    if kind=="atom":
        return node
    if kind=="exists":
        ans = reduce_exists(*xs)
    elif kind=="forall":
        if len(xs[0])>1 and xs[1].kind=="or" and xs[1].args[0].kind=="not":
            # Universal exhaustion: a counterexample is a missed candidate.
            first,*others = xs[1].args
            ans = negate(reduce_exists(xs[0],both(first.args[0],negate(either(*others)))))
        else:
            ans = forall(xs[0],logic(xs[1]))
    else:
        return Formula(kind,tuple(logic(x) for x in xs))
    ans = simplify(ans)
    if not free_symbols(ans):
        # Distribution duplicates scopes. Give each copy its own bound names.
        def freshen(t,mapping):
            k,a=t.kind,t.args
            if k=="atom":
                return atom(a[0].xreplace(mapping),a[1])
            if k in ("exists","forall"):
                new=tuple(sp.Dummy("local",real=True) for _ in a[0])
                return Formula(k,(new,freshen(a[1],{**mapping,**dict(zip(a[0],new))})))
            return Formula(k,tuple(freshen(y,mapping) for y in a))
        row, = solve(freshen(ans,{}))
        return both() if row["truth"] else either()
    return ans


def verify(formula, expected, label, linear=False):
    prefix,_ = prenex(formula)
    names = {sym for _,sym in prefix}
    if len(names)!=len(prefix) or names & free_symbols(formula):
        raise RuntimeError("Reused quantified variable")
    if not linear:
        if free_symbols(formula):
            raise RuntimeError("Expected a closed event")
        row, = solve(logic(formula))
        require(row["truth"]==expected,label)
        return
    solver = z3.SolverFor("LRA")
    solver.add(z3.Xor(to_z3(formula),expected))
    status = solver.check()
    if status==z3.unknown:
        raise RuntimeError(label+" unresolved: "+solver.reason_unknown())
    require(status==z3.unsat,label)


def shape(b=Q(1,16),a=Q(1,2),t=Q(1,4)):
    return (-1,a,t,Q(1,16),b)


class Fixture(Classification):
    """Only the candidate relation is replaced. The other predicates are production code."""
    def __init__(self,rows):
        super().__init__()
        self.rows = rows

    def candidate(self,x,z,s,i,l):
        def item(test,value,coords):
            return both(test,atom(z-value),*(atom(y-v) for y,v in zip(x,coords,strict=True)))
        return either(*(item(*row) for row in self.rows(l)))


def cutoff():
    c,l = sp.symbols("cut_level ray_penalty",real=True)
    z,u = z3.Reals("cut_level ray_penalty")
    count = 0
    for i in (Q(1,2),I,Q(2)):
        axis = A*min(i,1)
        for d,omit in [(0,False),(axis/2,False),(axis/2,True),(axis,True)]:
            model = Fixture(lambda x:[(atom(d-x,">") if omit else both(),
                                       axis+(x-d)/8,shape()),
                                      (both(),axis+x/8,shape(Q(1,8)))])
            cutoff = model.threshold(c,S,i)
            target = R(str(d))
            if count==0:
                reject(verify,cutoff,z>0,"lost zero",True)
            verify(cutoff,z==target,"threshold",True)
            verify(model.superposition(S,i,l),z3.And(u>0,u<target),"strict interval",True)
            if d and not omit:
                reject(verify,model.superposition(S,i,l),z3.And(u>0,u<=target),"closed interval",True)
            count += 1
    model = Fixture(lambda x:[])
    for s,i in [(0,I),(1,I),(S,0),(S,-1)]:
        verify(model.threshold(c,Q(s),Q(i)),False,"outside domain",True)
    verify(model.threshold(c,S,I),z==0,"empty candidate set",True)
    return count


def events():
    def simple(fn):
        return PhysicalEvents(Fixture(lambda l:[(both(),A/2,fn(l))]))
    left,right = shape(), shape(Q(1,12))
    def equal_rows(l):
        return [(both(),A/2,x) for x in (left,right)]
    persistent = PhysicalEvents(Fixture(equal_rows))
    exchange = PhysicalEvents(Fixture(lambda l:[
        (both(),A/2+(l-C)/4,left),(both(),A/2+(l-C)/8,right)]))
    co = PhysicalEvents(Fixture(lambda l:[(both(),A+(l-C)/8,left)]))
    absent = PhysicalEvents(Fixture(lambda l:[(atom(C-l,">"),A+(l-C)/8,left)]))
    seam = Q(1,8)
    fixed = simple(lambda l:shape(seam))
    crossing = simple(lambda l:shape(seam+l-C))
    reverse = simple(lambda l:shape(seam-l+C))
    contact = simple(lambda l:shape(seam+(l-C)**2))
    distinct = PhysicalEvents(Fixture(lambda l:[
        (atom(C-l,">="),A/2,left),(atom(l-C,">="),A/2,shape(Q(3,16)))]))
    transient = PhysicalEvents(Fixture(lambda l:[
        (both(),A/2,left),(atom(l-C),A/2,right)]))
    label = dict(strong_feature=1,physical_chambers=["++-+","++--"])
    zero_label = dict(strong_feature=1,physical_chambers=["++-+","++-+"])
    def test(ev,kind,x=C):
        return ev.event(kind,S,I,x,7)
    checks = [
        ("coexistence",test(co,"coexistence"),True),
        ("coexistence-neither-tie-nor-exchange",test(co,"tie"),False),
        ("before",test(co,"coexistence",C/2),False),
        ("after",test(co,"coexistence",2*C),False),
        ("unattained",test(absent,"coexistence"),False),
        ("persistent-tie",test(persistent,"tie"),True),
        ("persistent-no-exchange",test(persistent,"exchange"),False),
        ("crossed-values",test(exchange,"exchange"),True),
        ("isolated-extra-orbit",test(transient,"exchange"),False),
        ("isolated-extra-tie",test(transient,"tie"),True),
        ("persistent-interface",test(fixed,"interface"),True),
        ("persistent-no-change",test(fixed,"chamber-change"),False),
        ("activation",test(crossing,"chamber-change"),True),
        ("deactivation",test(reverse,"chamber-change"),True),
        ("tangency",test(contact,"chamber-change"),False),
        ("distinct-limits",test(distinct,"chamber-change"),False),
        ("finite",test(persistent,"nonisolated"),False),
        ("zero-canonical",fixed.phase([zero_label],False,S,I,C),True),
        ("wrong-zero",fixed.phase([label],False,S,I,C),False),
        ("repeated-label",persistent.phase([label,label],False,S,I,C),True),
        ("missing-orbit",persistent.phase([label],False,S,I,C),False),
        ("duplicate-description",simple(lambda l:left).phase([label,label],False,S,I,C),False),
        ("axes-only",absent.phase([],True,S,I,C),True),
        ("missing-co-winner",co.phase([],True,S,I,C),False),
        ("co-winner",co.phase([label],True,S,I,C),True)]
    # A closure at zero is different from a winner test at zero.
    open_ray = lambda s,i,l:both(atom(s-S),atom(i-I),atom(l,">"),atom(C-l,">"))
    for x,target in [(0,True),(C,True),(2*C,False)]:
        checks.append(("closure-"+str(x),fixed.closure(open_ray,S,I,Q(x)),target))
    checks.append(("no-zero-winner",test(co,"coexistence",Q(0)),False))
    for n,(name,formula,expected) in enumerate(checks,1):
        with stage("event-truth",case=name):
            verify(formula,expected,name)
            if name in ("activation","distinct-limits","repeated-label","tangency"):
                reject(verify,formula,not expected,name)
        emit("event-checked",completed=n,total=len(checks),case=name)
    return {name:expected for name,_,expected in checks}


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("cutoff-quantifiers"):
        count = cutoff()
    with stage("physical-events"):
        cases = events()
    paths = ["solver/"+k+".py" for k in ("critical_minimizer_graph","critical_graph_events",
             "exact_event_cells","exact_classification_query")]
    paths += ["experiments/"+Path(__file__).name,"experiments/check_m8_5_selection.py",
              "certificates/milestone-8-6-threshold-v1.json","results/milestone-8-1-reconciliation.md"]
    return dict(scope="Controlled relations, no assertion that these fixtures occur in the model",
                cutoff_cases=count,invalid_domains=4,empty_relation=True,events=cases,negative_controls=8,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in paths})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    require(data==json.loads(REPORT.read_bytes()),"Predicate receipt mismatch")
    print("Verified",len(data["events"]),"event and phase cases plus strict interval tests")
