"""M8.5 inverse equations from conditional residuals, plus degree and seam audits."""
import hashlib
import json
from math import prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"solver"))
from progress_log import stage, emit
import sympy as sp
import check_m8_4_coverage as physical
from check_unequal_stationary_maps import maps, s, d, f, g, w, L, r

q = 1-s
mu, v = q/2, q/3-q**2/4
a, b, t = physical.a, physical.b, physical.t
CODES = ("++--", "++-+", "++++")
REPORT = ROOT/"certificates/milestone-8-5-inverse-v1.json"


def check(actual, expected, label):
    if sp.cancel(actual-expected) != 0:
        raise ValueError(label)


def reject(actual, wrong):
    try:
        check(actual, wrong, "adverse test")
    except ValueError:
        return
    raise RuntimeError("False identity accepted")


def integrals():
    # F = S H(b) + q/t (P(b)-P(b-t)), where P' = H.
    u, H, P = physical.scalar()
    return {code: sp.expand((physical.S*H["++"].subs(u, b)
             + physical.q/t*(P["++"].subs(u, b)-P[code[2:]].subs(u, b-t)))
             .subs(physical.S, s)) for code in CODES}


def components(F, code):
    strong = {a:r, t:r*d, b:r*d*f}
    bias = {"++--": r*d*(1-d)*g, "++-+": r*d*(1-d+d*g),
            "++++": mu*(1-r*d*d+r*d)}[code]
    weak = {a:r*d*d, t:r*d, b:bias}
    data = {}
    for tag, formula, at in [("1", F["++-+"], strong), ("2", F[code], weak)]:
        loss, db, da = [sp.Poly(sp.cancel(expr.xreplace(at)), r)
                        for expr in (formula, formula.diff(b), formula.diff(a))]
        if loss.degree() > 2 or db.degree() > 1 or da.degree() > 1:
            raise ValueError("Unexpected degree in scale")
        data["F"+tag] = loss.as_expr()
        data["A"+tag] = loss.nth(2)
        data["B"+tag] = -loss.nth(1)/2
        data["K"+tag] = loss.nth(0)
        data["D"+tag], data["N"+tag] = db.nth(1), -db.nth(0)
        data["J"+tag] = da.as_expr()
    D, N = data["D1"], data["N1"]
    data.update(D=D, N=N, K=data["K1"]+w*data["K2"],
                E=N*data["D2"]-D*data["N2"])
    for name, key in [("Us","J1"), ("Uw","J2")]:
        data[name] = sp.expand(data[key].coeff(r)*N + data[key].subs(r,0)*D)
    return data


def verify_chart(F, code):
    z = components(F, code)
    implementation = maps(code)
    for key in ("D","N","K","A1","A2","B1","B2","D2","N2","Us","Uw","E"):
        check(implementation[key], z[key], code+" "+key)
    D, N = z["D"], z["N"]
    K, B = z["K"], z["B1"]+w*z["B2"]
    T = z["A1"]+w*z["A2"]+2*L*d**2
    J = z["F1"]+w*z["F2"]+2*L*r**2*d**2
    check(J, K-2*r*B+r*r*T, "objective")
    check(J.diff(r), 2*(r*T-B), "scale")
    check(J-r*J.diff(r)/2, K-r*B, "stationary value")
    check(J.diff(f), r*d*(r*D-N), "strong bias")
    weak = r*z["D2"]-z["N2"]
    k = {"++--": g, "++-+": 1-g, "++++": 0}[code]
    check(J.diff(g), w*r*d*((1-d) if code == "++--" else d)*weak, "weak bias")
    check(r*J.diff(r)-d*J.diff(d),
          r*(z["J1"]-w*d*d*z["J2"])+w*r*d*d*k*weak, "fixed interference")
    if code == "++++":
        check(weak, 0, "centered weak bias")
        check(z["F2"], v*((1-r*d*d)**2+(r*d)**2), "affine residual")
    return z


def seams(charts):
    mixed, common, affine = [charts[c] for c in CODES]
    for key in ("F2","J2","D2","N2","E","Uw"):
        check(mixed[key].subs(g,1), common[key].subs(g,0), "lower seam "+key)
    # At the upper seam the common prediction and the centered affine one
    # need not agree away from the centering condition.
    W = mu*(1-r*d*d+r*d)-r*d
    check(common["F2"].subs(g,1)-affine["F2"], W**2, "upper seam loss")
    check((r*common["D2"]-common["N2"]).subs(g,1), -2*W, "upper seam bias")
    check(common["J2"].subs(g,1)-affine["J2"], -2*mu*W, "upper seam signal")
    check(common["F2"].subs({d:1,g:f}), common["F1"].subs(d,1), "equal signals")
    reject(common["F2"].subs(g,1), affine["F2"])
    reject(common["Uw"], -common["Uw"])


def degrees(F):
    ratio, h, k, T, V = sp.symbols("ratio h k T V")
    products = []
    for code in CODES:
        affine = code == "++++"
        x = 1/ratio if affine else ratio
        first = F["++-+"].xreplace({a:x/T, t:1/T, b:(1-h)/T})
        bias = mu*(1+(1-1/x)/T) if affine else (1-k)/T
        second = F[code].xreplace({a:1/(x*T), t:1/T, b:bias})
        scaled = sp.cancel(T*T*(first+w*second-V)+2*L)
        variables = (ratio,h,T) if affine else (ratio,h,k,T)
        tests = [scaled.diff(h)] + ([] if affine else [scaled.diff(k)])
        tests += [scaled.diff(T), scaled-T*scaled.diff(T)]
        row = []
        for test in tests:
            num, den = sp.fraction(sp.cancel(test))
            if den.free_symbols-{ratio} or len(sp.Poly(den,ratio).terms()) != 1:
                raise ValueError("Extra denominator")
            row.append(sp.Poly(num,*variables).total_degree())
        products.append(dict(chart=code, degrees=row, isolated_complex_bound=prod(row)))
    recorded = json.loads((ROOT/"certificates/fiber-equation-audit-v1.json").read_text(encoding="utf8"))
    if sorted(products,key=str) != sorted(recorded["charts"],key=str):
        raise ValueError("Changed degree record")
    if 4+4*sum(item["isolated_complex_bound"] for item in products) != 9184:
        raise ValueError("Incorrect physical upper bound")
    return products


def run():
    reject(r*d, r*d*d)
    reject(1-d+d*g, (1-d)*g)
    with stage("independent-integrals"):
        F = integrals()
    charts = {}
    for i, code in enumerate(CODES):
        with stage("compare-inverse-chart", completed=i, total=3, weak=code):
            charts[code] = verify_chart(F,code)
            print("Verified",code,flush=True)
    with stage("boundary-and-equality"):
        seams(charts)
    with stage("degrees-before-isolation-assumption"):
        bounds = degrees(F)
    return dict(scope="Polynomial identities and degree bounds only, conditional on complex isolation for counting",
                adverse_controls=4, chart_components=36, bounds=bounds)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = run()
    paths = ["experiments/"+n for n in [Path(__file__).name,"check_m8_4_coverage.py",
             "check_unequal_stationary_maps.py", "check_intermediate_disappearance.py"]]
    paths += ["algebraic/unified_loss.py","certificates/fiber-equation-audit-v1.json"]
    data["source_sha256"] = {n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in paths}
    if sys.argv[1:] == ["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    if data != json.loads(REPORT.read_text(encoding="utf8")):
        raise ValueError("Inverse receipt mismatch")
    print("Verified inverse maps, seams, equal signals and degree products")
