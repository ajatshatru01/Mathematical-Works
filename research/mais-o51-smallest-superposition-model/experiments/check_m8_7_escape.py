"""Independent finite check of every possible dominant system as the ratio diverges.

One checker uses integer Fourier-Motzkin elimination with strict inequalities.
The second uses exact linear real arithmetic and searches for omitted patterns.
See the audit for the subsequence argument turning escape into a dominant system.
"""
import hashlib
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
from progress_log import stage, emit
import sympy as sp
import z3

INPUT = ROOT/"certificates/milestone-8-7-equations-v1.json"
REPORT = ROOT/"certificates/milestone-8-7-escape-v2.json"
s,w,L,C,H,K,U = sp.symbols("s w L C H K U")
q = 1-s
v = q/3-q**2/4
Q = sp.Rational


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("False assertion accepted")


def feasible(data):
    # (c, h, k, t), strict means c+h*X+k*Y+t*Z > 0, otherwise >= 0.
    rows = list(data)
    while True:
        unique = {}
        for coeff,strict in rows:
            if not any(coeff[1:]):
                if coeff[0]<0 or (strict and coeff[0]==0):
                    return False
                continue
            scale = gcd(*coeff)
            key = tuple(n//scale for n in coeff)
            unique[key] = strict or unique.get(key,False)
        if not unique:
            return True
        def cost(i):
            return sum(c[i]>0 for c in unique)*sum(c[i]<0 for c in unique)
        j = min(range(1,len(next(iter(unique)))),key=cost)
        rows,lower,upper = [],[],[]
        for c,strict in unique.items():
            part = c[:j]+c[j+1:]
            if not c[j]:
                rows.append((part,strict))
            else:
                (lower if c[j]>0 else upper).append((c[j],part,strict))
        for p,lo,b1 in lower:
            for n,hi,b2 in upper:
                rows.append((tuple(p*y-n*x for x,y in zip(lo,hi)),b1 or b2))


def enumerate_faces(row,base):
    def visit(index,top,conditions):
        if index==len(row):
            if len(top)>1:
                yield top,conditions
            return
        diff = tuple(a-b for a,b in zip(row[index],row[top[0]]))
        rev = tuple(-u for u in diff)
        for leaders,extra in ((top,[(rev,True)]),((index,),[(diff,True)]),
                              (top+(index,),[(rev,False),(diff,False)])):
            if index+1==len(row) and len(leaders)<2:
                continue
            updated = conditions+extra
            if feasible(updated):
                yield from visit(index+1,leaders,updated)
    yield from visit(1,(0,),base)


def enumerate_all(rows):
    live = [((),[])]
    for name,row in rows.items():
        live = [(prior+(face,),domain) for prior,base in live
                for face,domain in enumerate_faces(row,base)]
        emit("tied-leading-sets",equation=name,remaining=len(live))
    return {key for key,_ in live}


def z3_faces(rows):
    weights = (1,*z3.Reals("X Y Z"))
    solver = z3.SolverFor("QF_LRA")
    groups = []
    for name,row in rows.items():
        t = z3.Real("max_"+name)
        values = [sum(a*b for a,b in zip(p,weights)) for p in row]
        group = [z3.If(t==val,1,0) for val in values]
        solver.add(*(t>=val for val in values),z3.Sum(group)>=2)
        groups.append([t==val for val in values])
    result = set()
    while True:
        status = solver.check()
        if status==z3.unsat:
            return result
        if status!=z3.sat:
            raise RuntimeError("Undecided dominant sets")
        m = solver.model()
        face = tuple(tuple(i for i,b in enumerate(group) if z3.is_true(m.eval(b))) for group in groups)
        require(face not in result,"duplicate pattern")
        result.add(face)
        solver.add(z3.Or(*(b!=m.eval(b) for group in groups for b in group)))


def selected(rows,weight):
    key = []
    for row in rows.values():
        powers = [sum(y*z for y,z in zip(e,(1,*weight))) for e in row]
        key.append(tuple(i for i,p in enumerate(powers) if p==max(powers)))
    return tuple(key)


def match(left,right):
    require(left==right,"incorrect list of leading systems")


def exact(expr):
    require(not sp.sympify(expr).has(sp.Float),"inexact coefficient")


def same(left,right):
    exact(left)
    exact(right)
    require(sp.cancel(left-right)==0,"wrong leading identity")


def leading(supports,face):
    result = {}
    for (name,row),indices in zip(supports.items(),face,strict=True):
        total = 0
        for i in indices:
            term = row[i]
            c = sp.sympify(term["coefficient"],locals={"s":s,"w":w,"C":C,"L":L})
            total += c*sp.prod(z**n for z,n in zip((sp.S.One,H,K,U),term["exp"],strict=True))
        result[name]=sp.factor(total)
        exact(result[name])
    return result


def contradiction(case,forms):
    # H,K,U are nonzero complex leading amplitudes. C and w are positive.
    A,B,E = [forms[k] for k in ("value","cross","strong")]
    if case in ("linear","linear-boundary","affine"):
        D = w*v if case=="affine" else q/3
        same(A,D-C*U**2)
        same(B,2*D-2*C*U)
        same(A-U*B/2,D*(1-U))
    elif case=="small-scale":
        same(E,s*q*H**2+q*q*H**3/3)
        same(A+H*E/4,-s*q*H**3/12)
    elif case=="large-scale":
        same(E,s*q*H**2+q*q*H**3*U/3)
        same(B,q*q*H**4/12-2*C*U)
        same(A,-s*q*H**3/3-C*U**2)
        same(A+H*E/3-U*B*Q(4,3),5*C*U**2/3)
    elif case=="mixed-cancellation":
        F = forms["weak"]
        same(E,s*q*H**2+q*q*H**3*(1+U)/3)
        same(F,q*K*(K+q*U))
        Bs,Bw = q*q*H**4/12,q*q*K**2/2
        same(B,Bs+w*Bw)
        same(A+H*E/3+w*K*F/3,(1+4*U)*Bs/3+2*U*w*Bw/3)
        # Thus (1+2U) Bs=0. Solve the remaining nonzero factors.
        at = {U:-Q(1,2)}
        same((E/H**2).subs(at),q*q*(H+6*s/q)/6)
        same((F/K).subs(at),q*(K-q/2))
        same(B.subs({H:-6*s/q,K:q/2}),108*s**4/q**2+w*q**4/8)
    else:
        raise RuntimeError("unclassified balance")


def audit_chart(chart):
    code = chart["chart"]
    entries = chart["supports"]
    rows = {k:[tuple(t["exp"]) for t in items] for k,items in entries.items()}
    if code=="++++":
        cases = {"affine":(-Q(2,3),0,1)}
    else:
        Y = -Q(2,3) if code=="++-+" else 0
        cases = {"linear":(0,Y,1),"linear-boundary":(Q(1,2),Y,1),
                 "large-scale":(Q(4,5),Y,Q(6,5))}
        if code=="++-+":
            cases["small-scale"]=(1,0,-1)
        else:
            cases["mixed-cancellation"]=(1,1,1)
    wanted = {selected(rows,weight) for weight in cases.values()}
    with stage("integer-elimination",chart=code):
        actual = enumerate_all(rows)
        match(actual,wanted)
        require(len(wanted)==len(cases),"duplicated reference weight")
        reject(match,actual,wanted-{min(wanted)})
    with stage("independent-linear-arithmetic",chart=code):
        match(actual,z3_faces(rows))
    summary = []
    for name,weight in cases.items():
        face = selected(rows,weight)
        forms = leading(entries,face)
        contradiction(name,forms)
        reject(contradiction,name,{**forms,"value":forms["value"]+1})
        summary.append(dict(case=name,representative=list(map(str,weight)),
                            leaders=[list(indices) for indices in face],
                            forms={k:str(z) for k,z in forms.items()}))
    return dict(chart=code,cases=summary)


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    reject(exact,sp.Float(1)*H)
    x,y = (0,1,0,0),(0,-1,0,0)
    require(feasible([(x,False),(y,False)]),"lost equality")
    reject(match,feasible([(x,True),(y,False)]),True)
    reject(match,feasible([((0,1,-1,0),False),((0,0,1,-1),True),
                           ((0,-1,0,1),False)]),True)
    data = json.loads(INPUT.read_bytes())
    for name,digest in data["source_sha256"].items():
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,"stale input")
    charts = []
    for i,chart in enumerate(data["charts"],1):
        result = audit_chart(chart)
        charts.append(result)
        emit("escape-checked",completed=i,total=3,cases=len(result["cases"]))
    match([len(y["cases"]) for y in charts],[4,4,1])
    names = ["experiments/"+Path(__file__).name,"certificates/"+INPUT.name,
             "certificates/milestone-8-7-seam-v1.json"]
    return dict(scope="All tied dominant sets for ratio growth with coefficient identities",
                charts=charts,negative_controls=15,
                supersedes="milestone-8-7-escape-v1.json (inexact coefficients, excluded)",
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    match(data,json.loads(REPORT.read_bytes()))
    print("Verified all nine dominant systems by two exact enumerations")
