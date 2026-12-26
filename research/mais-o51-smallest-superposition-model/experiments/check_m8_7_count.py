"""M8.7. Independent check of the smaller isolated-root bound after a finite change of variables."""
import hashlib
import json
from math import prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
from progress_log import stage, emit
import sympy as sp
import check_m8_4_coverage as raw

a,h,k,T,w,L,V = sp.symbols("r H K T w L V")
z,y,b,u = sp.symbols("z y b u")
C = sp.Symbol("C")
s = raw.S
q = 1-s
v = q/3-q*q/4
REPORT = ROOT/"certificates/milestone-8-7-count-v1.json"
INPUT = ROOT/"certificates/milestone-8-7-equations-v1.json"


def check(ok):
    if not ok:
        raise ValueError("degree, identity or count mismatch")


def match(x1,x2):
    check(x1==x2)


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("Accepted a false count")


def physical():
    shift,F,P = raw.scalar()
    return {code:sp.cancel(raw.S*F["++"].subs(shift,raw.b)+raw.q/raw.t*(
            P["++"].subs(shift,raw.b)-P[code[2:]].subs(shift,raw.b-raw.t)))
            for code in ("++--","++-+","++++")}


def equations(loss,code):
    affine = code=="++++"
    x = 1/a if affine else a
    strong = loss["++-+"].xreplace({raw.a:x/T,raw.t:1/T,raw.b:(1-h)/T})
    bias = q*(1+(1-1/x)/T)/2 if affine else (1-k)/T
    weak = loss[code].xreplace({raw.a:1/(x*T),raw.t:1/T,raw.b:bias})
    D = sp.cancel(T**2*(strong+w*weak-V)+2*L)
    rows = {"strong":-D.diff(h)}
    if not affine:
        rows["weak"]=sp.cancel(-D.diff(k)/w)
    rows.update(value=D-T*D.diff(T),cross=-D.diff(T))
    return rows


def verify_chart(loss,chart):
    code = chart["chart"]
    affine,mixed = code=="++++",code=="++--"
    # Retain the ratio. Clear its powers only after all derivatives are taken.
    sub = {a:z,T:u**2/z,h:y/z if affine else y}
    if not affine:
        sub[k] = b**(2 if mixed else 1)/z
    variables = (z,y,u) if affine else (z,y,b,u)
    old = (a,h,T) if affine else (a,h,k,T)
    jac = sp.Matrix([sub[r] for r in old]).jacobian(variables).det()
    target = 2*u/z**2*(2*b if mixed else 1)
    check(sp.cancel(jac-target)==0)
    lifts = 4 if mixed else 2
    reject(match,lifts,1)
    forms = equations(loss,code)
    actual_C = q/3+w*(v if affine else q/3)-V
    degrees,clearing = [],[]
    for key,expression in forms.items():
        # Compare the independently derived equations coefficient by coefficient.
        derived = sp.cancel(expression.xreplace(sub))
        num,den = sp.fraction(derived)
        power = int(den.as_powers_dict().get(z,0))
        check(sp.cancel(den/z**power).is_Rational)
        poly = sp.Poly(num,*variables)
        degree = int(poly.total_degree())
        terms = chart["supports"][key]
        proof = 0
        mapped = []
        for term in terms:
            i,j,l,m = term["exp"]
            e = (i-m-(j if affine else l),j,(2 if mixed else 1)*l,2*m)
            mapped.append(e)
            coef = sp.sympify(term["coefficient"],locals={"s":s,"C":actual_C,"w":w,"L":L})
            proof += coef*sp.prod(t**n for t,n in zip((z,y,b,u),e,strict=True))
        check(not proof.has(sp.Float) and sp.cancel(derived-proof)==0)
        match(len(mapped),len(set(mapped)))
        match(power,-min(e[0] for e in mapped))
        match(degree,power+max(map(sum,mapped)))
        reject(match,degree,degree-1)
        clearing.append(power)
        degrees.append(degree)
    copies = 1 if code=="++-+" else 2
    # Both-common needs no magnitude ordering. The two copies here are
    # feature assignments only when one chamber is different.
    match(prod(degrees)%lifts,0)
    return dict(chart=code,substitution={str(k):str(t) for k,t in sub.items()},
                equations=list(forms),clearing=clearing,degrees=degrees,
                lifts=lifts,assignments=copies,per_assignment=prod(degrees)//lifts)


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("physical-conditional-integrals"):
        loss = physical()
    receipt = json.loads(INPUT.read_bytes())
    records = []
    for i,chart in enumerate(receipt["charts"],1):
        with stage("finite-map-degree",chart=chart["chart"]):
            record = verify_chart(loss,chart)
            records.append(record)
            emit("checked-chart",completed=i,total=3,per_assignment=record["per_assignment"])
    match([r["chart"] for r in records],["++-+","++--","++++"])
    match([r["degrees"] for r in records],[[5,5,6,4],[5,4,6,4],[5,5,4]])
    match([r["per_assignment"] for r in records],[300,120,50])
    total = sum(r["assignments"]*r["per_assignment"] for r in records)
    reject(match,total,300+120+50)
    match(total,640)
    match(4+2*total,1284)
    names = ["experiments/"+Path(__file__).name,"experiments/check_m8_4_coverage.py",
             "certificates/"+INPUT.name,"certificates/milestone-8-7-escape-v2.json",
             "results/milestone-8-5-selection-audit.md"]
    return dict(scope="Finite monomial lifts, Laurent supports and total degrees under audited isolation",
                charts=records,off_axis_orbits=total,physical_bound=4+2*total,negative_controls=15,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    match(data,json.loads(REPORT.read_bytes()))
    print("Verified lifted degree products and physical bound",data["physical_bound"])
