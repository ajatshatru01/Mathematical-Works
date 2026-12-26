"""Compare the generated ordered tests to independent physical residuals at unequal I."""
import hashlib
import json
from functools import lru_cache
from pathlib import Path
import sys

import check_m8_5_inverse as physical
from check_m8_5_inverse import d, f, g, s, r, w, sp
from progress_log import stage, emit
import inverse_critical_selector_v2 as inv
import z3

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT/"certificates/milestone-8-5-filters-v1.json"
Q = sp.Rational
S, I, penalty = Q(2,5), Q(7,4), Q(1,73)
mu = (1-S)/2
v = (1-S)/3-mu**2
axis = min(1,I)*v


@lru_cache(None)
def decode(x):
    if z3.is_rational_value(x):
        return Q(x.numerator_as_long(), x.denominator_as_long())
    if z3.is_const(x):
        return {"shape_d":d,"shape_f":f,"shape_g":g}[str(x)]
    parts = [decode(y) for y in x.children()]
    k = x.decl().kind()
    if k == z3.Z3_OP_ADD: return sum(parts)
    if k == z3.Z3_OP_MUL: return sp.prod(parts)
    if k == z3.Z3_OP_POWER: return parts[0]**parts[1]
    if k == z3.Z3_OP_SUB: return parts[0]-sum(parts[1:])
    if k == z3.Z3_OP_UMINUS: return -parts[0]
    if k == z3.Z3_OP_DIV: return parts[0]/parts[1]
    raise ValueError("Unsupported expression "+str(x.decl()))


def compare(test, relation, expected):
    # Normalize to a positive quantity, a nonnegative quantity, or zero.
    kind = {z3.Z3_OP_GT:(">",1),z3.Z3_OP_LT:(">",-1),
            z3.Z3_OP_GE:(">=",1),z3.Z3_OP_LE:(">=",-1),z3.Z3_OP_EQ:("=",1)}
    op, direction = kind[test.decl().kind()]
    if op != relation:
        raise ValueError("Incorrect comparison")
    actual = direction*(decode(test.arg(0))-decode(test.arg(1)))
    # Allow exactly a positive constant times an integral power of d.
    def normalize(expr):
        p, q = sp.fraction(sp.cancel(expr))
        def remove(poly):
            terms = sp.Poly(poly, d, f, g)
            degree = min(a for a,b,c in terms.monoms())
            return sp.cancel(poly/d**degree)
        if not q or remove(q).is_positive is not True or remove(q).free_symbols:
            raise ValueError("Unproved denominator")
        return sp.Poly(remove(p),d,f,g)
    a, b = normalize(actual), normalize(expected)
    if b.is_zero or a.LC()*b.LC() <= 0 or a.monic() != b.monic():
        raise ValueError("Wrong polynomial or sign")


def expected_tests(z, orientation, code, m, weight):
    D,N = z["D"],z["N"]
    scale = N/D
    xs = z["F1"].subs(r,scale)*D**2
    xw = z["F2"].subs(r,scale)*D**2
    first,second = (xw,xs) if orientation else (xs,xw)
    J = z["F1"]+weight*z["F2"]+2*penalty/m*r*r*d*d
    level = m*(J-r*J.diff(r)/2).subs(r,scale)*D
    mixed = code == "++--"
    yield ">", d
    yield ">" if orientation or mixed else ">=", 1-d
    yield ">", f
    yield ">", 1-f
    yield ">", D
    yield ">", N
    yield ">", -z["Us"]
    yield ">", -z["Uw"]
    yield "=", z["Us"]-weight*d*d*z["Uw"]
    yield "=", D*J.diff(r).subs(r,scale)
    if code == "++++":
        yield ">=", mu*(D-N*d*d+N*d)-N*d
    else:
        yield "=", z["E"]
        yield ">" if mixed else ">=", g
        yield ">", 1-g
    yield ">=", axis*D-level
    yield ">=", level
    yield ">=", (I-1)*(first-second)
    yield ">", v*D**2-first-second


def run():
    x = z3.Real("shape_d")
    for bad in (x<0,x>=0,x*(1-x)>0):
        try:
            compare(bad,">",d)
        except ValueError:
            continue
        raise RuntimeError("Accepted sign, boundary or extra-factor corruption")
    with stage("asymmetric-production-charts"):
        charts,A,_ = inv.build(list(map(str,(S,I,penalty))))
        physical.check(decode(A),axis,"axis")
        F = physical.integrals()
        by_code = {code:physical.components(F,code) for code in physical.CODES}
    counts = []
    if len(charts) != 6:
        raise ValueError("Missing charts")
    for i,chart in enumerate(charts):
        with stage("compare-physical-guards", index=i):
            orientation, code = i//3, physical.CODES[i%3]
            variables = (d,f) if code=="++++" else (d,f,g)
            if (orientation,code,variables) != (chart["orientation"],chart["code"],
                                               tuple(map(decode,chart["variables"]))):
                raise ValueError("Chart metadata")
            m, weight = (I,1/I) if orientation else (1,I)
            z = {k:y.subs({s:S,w:weight}) for k,y in by_code[code].items()}
            for key,value in dict(m=m,q=1-S,N=z["N"],D=z["D"],K=z["K"],
                                  B=z["B1"]+weight*z["B2"]).items():
                physical.check(decode(chart[key]),value,key)
            tests = list(expected_tests(z,orientation,code,m,weight))
            for test,(op,expression) in zip(chart["tests"],tests,strict=True):
                compare(test,op,expression)
            counts.append(len(tests))
            emit("guards-checked",completed=i+1,total=6,guards=len(tests))
    names = ["experiments/"+Path(__file__).name,"certificates/milestone-8-5-inverse-v1.json",
             "certificates/milestone-8-5-selection-v1.json"]
    return dict(parameters=list(map(str,(S,I,penalty))),guards=counts,
                scope="Fixed parameters, polynomial comparisons in all shape variables",
                negative_controls=3,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    result = run()
    if sys.argv[1:] == ["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(result,out,indent=2)
            out.write("\n")
    if result != json.loads(REPORT.read_text(encoding="utf8")):
        raise ValueError("Filter receipt mismatch")
    print("Verified",sum(result["guards"]),"generated comparisons for unequal importance")
