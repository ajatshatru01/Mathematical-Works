"""M8.7. Derive moment supports by raw integration, then audit seams and total degrees."""
import hashlib
import json
from math import prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
from progress_log import stage, emit
import sympy as sp
import check_finite_fibers as frozen
import audit_fiber_equations as old_degrees

s,x,h,k,a,T,w,C,L,V = sp.symbols("s x h k a T w C L V")
q = 1-s
v = q/3-q*q/4
codes = ("++-+","++--","++++")
REPORT = ROOT/"certificates/milestone-8-7-equations-v1.json"


def need(cond,label):
    if not cond:
        raise ValueError(label)


def same(lhs,rhs,label="identity"):
    need(sp.cancel(lhs-rhs)==0,label)


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("False equation accepted")


def raw_moments():
    X,Y = sp.symbols("X Y")
    P = x*X-Y+1-h
    rows = {code:[] for code in codes}
    for integrand in (P**2,2*X*P):
        # The atom Y=0 is active for all three continuations.
        edge = s*s*integrand.subs({X:0,Y:0})+s*q*sp.integrate(integrand.subs(Y,0),(X,0,1))
        full = sp.integrate(integrand,(Y,0,1))
        part = sp.integrate(integrand,(Y,0,1-h+x*X))
        for code in codes:
            if code=="++++":
                line,square = full,sp.integrate(full,(X,0,1))
            elif code=="++--":
                line,square = part,sp.integrate(part,(X,0,1))
            else:
                line = part
                square = sp.integrate(part,(X,0,h/x))+sp.integrate(full,(X,h/x,1))
            rows[code].append(sp.cancel(edge+s*q*line.subs(X,0)+q*q*square))
    for code,(A,B) in rows.items():
        same(B,A.diff(x),"twice the cross moment")
        rows[code] = (A,B,sp.cancel(-A.diff(h)+T*B.diff(h)))
    return rows


def seams(rows):
    common,mixed,active = (rows[c] for c in codes)
    A,B,E = common
    same(A-active[0],-s*q*h**3/3-q**2*h**4/(12*x))
    same(mixed[0]-A,q*q*(h-x)**4/(12*x))
    reject(same,B,2*A.diff(x))
    reject(same,mixed[0]-A,-q*q*(h-x)**4/(12*x))
    for other,knot in ((mixed,x),(active,0)):
        delta = sp.cancel(A-other[0]-T*(B-other[1]))
        for i in range(3):
            for j in range(3-i):
                same(delta.diff(x,i).diff(h,j).subs(h,knot),0,"corner derivatives")
        reject(same,delta.diff(h,3).subs(h,knot),0)
    center = 1-q*(T+1-x)/2
    same(active[2].subs(h,center),0)
    centered = v*((T-x)**2+1)
    same(q*T**2/3+active[0]-T*active[1],centered+(h-center)**2)
    reject(same,q*T**2/3+active[0]-T*active[1],centered)
    # Fixed positive ratio. Common can lose its cubic at T=-x.
    same(sp.Poly(E,h).nth(2),s*q)
    same(sp.Poly(E,h).nth(3),q*q*(x+T)/(3*x*x))
    same(sp.Poly(E.subs(T,-x),h).nth(3),0)
    same(sp.Poly(mixed[2],h).nth(2),q)
    same(sp.Poly(mixed[2],h).nth(1).diff(T),q*q)
    same(sp.Poly(mixed[1],h).nth(2),q*q/2)


def support(expr,variables):
    # Return Laurent exponents in (a,h,k,T) with a nonzero. Prove that
    # specializing S,w,L,C cannot delete or add any monomial.
    m = sp.Symbol("m")
    num,den = sp.fraction(sp.cancel(expr))
    power = den.as_powers_dict().get(a,0)
    scale = sp.cancel(den/a**power)
    need(scale.is_Rational and scale>0,"nonmonomial denominator")
    poly = sp.Poly(num,*variables)
    row = []
    for degrees,coef in poly.terms():
        coef = sp.factor(coef/scale)
        n,d = sp.fraction(sp.cancel(coef.subs(s,m/(1+m))))
        def sign(p):
            signs = {int(sp.sign(c)) for c in sp.Poly(p,m,w,L,C,domain=sp.QQ).coeffs()}
            need(len(signs)==1 and 0 not in signs,"coefficient may vanish")
            return signs.pop()
        powers = dict(zip(variables,degrees))
        powers[a] -= int(power)
        row.append(dict(exp=[int(powers.get(z,0)) for z in (a,h,k,T)],
                        coefficient=str(coef),sign=sign(n)*sign(d)))
    return row,int(poly.total_degree()),int(power)


def system(rows,code):
    affine = code=="++++"
    ratio = 1/a if affine else a
    A,B,E = [z.subs(x,ratio) for z in rows["++-+"]]
    if affine:
        U,W = v*(a*a+1),2*v*a
    else:
        U,W,F = [z.subs({x:1/ratio,h:k}) for z in rows[code]]
    b = B+w*W
    gap = A+w*U+2*L
    J = C*T*T-T*b+gap
    same(-J.diff(h),E)
    if not affine:
        same(-J.diff(k),w*F)
    same(J.diff(T),2*C*T-b)
    same(J-T*J.diff(T),gap-C*T*T)
    variables = (a,h,T) if affine else (a,h,k,T)
    eqs = {"strong":E}
    if not affine:
        eqs["weak"]=F
    eqs.update(value=gap-C*T*T,cross=b-2*C*T)
    rows_out,denoms,deg = {},{},{}
    actual_C = q/3+w*(v if affine else q/3)-V
    for key,expr in eqs.items():
        row,degree,power = support(expr,variables)
        rows_out[key],denoms[key],deg[key] = row,power,degree
        num,den = sp.fraction(sp.cancel(expr.subs(C,actual_C)))
        need(sp.cancel(den/a**power).is_Rational,
             "ratio denominator changed")
        need(sp.Poly(num,*variables).total_degree()==degree,"specialization changed degree")
    degrees = [deg[n] for n in ("strong","weak","cross","value") if n in deg]
    return dict(chart=code,denominator_powers=denoms,supports=rows_out,
                degrees=degrees,isolated_complex_bound=prod(degrees))


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with stage("integrate-active-slices"):
        rows = raw_moments()
        seams(rows)
        reject(support, (2*s-1)*a+h,(a,h,T))
        reject(support, h/(a+1),(a,h,T))
    with stage("replay-frozen-checks"):
        prior = frozen.check()
        need(prior==json.loads((ROOT/"certificates/finite-fiber-identities-v1.json").read_bytes()),
             "old identity replay")
        for code in codes[:2]:
            for expr,old in zip(rows[code],prior["maps"][code],strict=True):
                same(expr,sp.sympify(old,locals={"a":x,"s":s,"T":T,"h":h}),"old formulas")
        audit = old_degrees.run()
        need(audit==json.loads((ROOT/"certificates/fiber-equation-audit-v1.json").read_bytes()),
             "old degrees replay")
    charts = []
    for i,code in enumerate(codes):
        with stage("laurent-supports",chart=code):
            data = system(rows,code)
            need(all(data[key]==value for key,value in audit["charts"][i].items()),"degree comparison")
            charts.append(data)
            emit("chart-checked",completed=i+1,total=3,chart=code,degrees=data["degrees"])
    bound = 4+4*sum(r["isolated_complex_bound"] for r in charts)
    need(bound==9184,"unexpected bound")
    names = ["experiments/"+p+".py" for p in (Path(__file__).stem,"check_finite_fibers",
             "audit_fiber_equations","check_equal_importance_restricted_crossing")]
    names += ["algebraic/unified_loss.py","certificates/finite-fiber-identities-v1.json",
              "certificates/fiber-equation-audit-v1.json","results/finite-minimizing-fibers.md",
              "results/milestone-8-3-master-theorem.md","results/milestone-8-5-selection-audit.md"]
    return dict(scope="Equation derivation, coefficient signs, seams and isolated-root degree products",
                variables=["a","h","k","T"],charts=charts,conditional_bound=bound,
                negative_controls=7,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    need(data==json.loads(REPORT.read_bytes()),"Equation receipt mismatch")
    print("Verified moment and growth supports, seams and conditional degree counts")
