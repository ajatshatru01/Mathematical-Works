"""Finite exact disappearance and regularization-ray selector for MAIS-O51.

Input ratios normalize the first feature's importance to 1. For 'vary' the
output is a cylindrical partition with root indices over its parent cells.
No floating point arithmetic is used in selection.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
import os
from pathlib import Path
import sys

import sympy as sp
from z3.z3num import Numeral, RealVar, isolate_roots
from threshold_cells import cells, distinct, factors, project, rational, value, roots
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algebraic"))
from unified_loss import chamber_moment
from progress_log import stage,emit

S,I,L,U,R,H,J=sp.symbols("S I lambda gain r h1 h2",real=True)
SHAPE=(R,H,J)
CODES=("++--","++-+","++++")


def shape_order():
    """Lifting order; projection eliminates the last listed variable first."""
    names=os.environ.get('MAIS_SHAPE_ORDER','r,h1,h2').split(',')
    byname=dict(zip(('r','h1','h2'),SHAPE))
    if len(names)!=3 or set(names)!=set(byname):
        raise ValueError('MAIS_SHAPE_ORDER must permute r,h1,h2')
    return tuple(byname[name] for name in names)


def numerator(expr):
    """Clear rational denominators, preserving signs on r>0."""
    n,d=sp.fraction(sp.cancel(expr))
    coeff,powers=sp.factor_list(d)
    if any(p!=R for p,e in powers):
        raise ArithmeticError(f"unexpected shape denominator {d}")
    return sp.expand(n*sp.sign(coeff))


@lru_cache(maxsize=128)
def moments(s,first,code):
    signal=sp.Dummy("signal")
    h=H if first else J
    m=chamber_moment(s,signal,-1,h,code)
    alpha=R if first else 1/R
    return m.subs(signal,alpha),(m.diff(signal)/2).subs(signal,alpha)


@dataclass
class Chamber:
    codes: tuple
    tests: list  # (polynomial, positive/weak/equality)
    boundary: sp.Expr
    scale_numerator: sp.Expr
    axis_gain: sp.Expr


def geometrically_possible(codes):
    """Exact positive-bias feasibility exclusion, independent of parameters.

    For two ++-- outputs A=1-h1-r>0 and B=r*(1-h2)-1>0.
    But r*A+B=-(r-1)^2-r*(h1+h2)<0. No such shape exists.
    Other codes are retained; geometric feasibility alone is not optimality.
    """
    return tuple(codes)!=("++--","++--")


def build(s,i,mode,lam=L,include_infeasible=False):
    q=1-s
    v=q/3-q*q/4
    D=(1+i)*q/3-i*v
    cases=[]
    for ca,cb in product(CODES,repeat=2):
        if (ca,cb)==("++++","++++"):
            continue
        if not include_infeasible and not geometrically_possible((ca,cb)):
            emit('chamber_pruned',chamber=[ca,cb],reason='positive_bias_geometry_contradiction')
            continue
        left,bl=moments(s,True,ca)
        right,br=moments(s,False,cb)
        A=left+i*right
        B=bl+i*br
        tests=[(R,">"),(H,">"),(J,">")]
        for c,h,a in ((ca,H,R),(cb,J,1/R)):
            for sign,corner in zip(c[2:],(h-1,h+a-1)):
                tests.append((numerator(corner if sign=="+" else -corner),">=" if sign=="+" else ">"))
        tests.append((numerator(B),">"))
        gain=D if mode=="threshold" else U
        p=numerator(B**2-gain*(A+2*lam))
        cases.append(Chamber((ca,cb),tests,p,B,D))
    return sp.cancel(D),cases


def descend(polys,order,first):
    levels={}
    active=tuple(sorted({f for p in polys for f in factors(p)},key=sp.default_sort_key))
    for j in range(len(order)-1,first-1,-1):
        levels[j]=active
        if j>first:
            active=project(active,order[j])
    return levels


def passes(test,order,point):
    poly,rel=test
    sign=value(poly,order,point).sign()
    return sign>0 if rel==">" else sign>=0


def shape_fiber(case,levels,order,parent,mode,keep=True):
    nodes=[]
    size=0
    above=False
    for j in range(len(parent),len(order)):
        if j not in levels:
            raise ValueError("incomplete shape tower")
    def visit(point,path,dim):
        nonlocal size,above
        depth=len(point)
        known=set(order[:depth])
        for test in case.tests:
            if test[0].free_symbols<=known and not passes(test,order[:depth],point):
                return
        if depth==len(order):
            sign=value(case.boundary,order,point).sign()
            if sign>0 and mode=="threshold":
                above=True
            if sign==0:
                size=float("inf") if dim else size+2
                if keep:
                    n,b=sp.fraction(sp.cancel(case.scale_numerator))
                    B=value(n,order,point)/value(b,order,point)
                    gain=value(case.axis_gain if mode=="threshold" else U,order,point)
                    scale=gain/B
                    r,h1,h2=(point[order.index(symbol)] for symbol in SHAPE)
                    corners=((h1-one,h1+r-one),(h2-one,h2+one/r-one))
                    nodes.append({"codes":case.codes,"shape_cells":path,"dimension":dim,
                                  "shape_variable_order":[str(symbol) for symbol in order[-3:]],
                                  "strong_feature":1 if r>one else 2 if r<one else "equal",
                                  "interfaces":[[k for k,c in enumerate(row,2) if c.is_zero()] for row in corners],
                                  "sample":[v.sexpr() for v in (r,h1,h2)],
                                  "sample_squared_weights":[(scale*r).sexpr(),(scale/r).sexpr()],
                                  "sample_biases":[(scale*h1).sexpr(),(scale*h2).sexpr()]})
            return
        for idx,pt,section in cells(levels[depth],order[:depth+1],point):
            visit(point+(pt,),path+[idx],dim+int(not section))
    one=rational(1)
    visit(parent,[],0)
    return above,size,nodes


def encoded_count(count):
    return "continuum" if count==float("inf") else count


def real_input(text):
    """Rational or real algebraic via JSON [descending integer coefficients,index].

    Root indices are one-based among distinct real roots of the polynomial.
    """
    if text=="vary":
        return None,None
    if text.startswith("["):
        coeff,idx=json.loads(text)
        if not coeff or not all(type(c) is int for c in coeff) or coeff[0]==0:
            raise ValueError("expected a nonzero integer leading coefficient")
        x=RealVar(0)
        from z3 import RealVal
        expr=RealVal(0)
        for c in coeff:
            expr=expr*x+c
        rr=distinct(isolate_roots(expr))
        if type(idx) is not int or not 1<=idx<=len(rr):
            raise ValueError("invalid real root index")
        return None,rr[idx-1]
    frac=Fraction(text)
    p=sp.Rational(frac.numerator,frac.denominator)
    return p,rational(p)


def normalized_run(sarg,iarg,mode,penalty=None):
    s0,sv=real_input(sarg)
    i0,iv=real_input(iarg)
    zero,one=rational(0),rational(1)
    if sv is not None and not zero<sv<one:
        raise ValueError("sparsity must be interior")
    if iv is not None and not zero<iv<=one:
        raise ValueError("normalize I>1 by feature swap and lambda/I")
    fixed=[]
    varying=[]
    for symbol,expr,num in ((S,s0,sv),(I,i0,iv)):
        if expr is None:
            (fixed if num is not None else varying).append((symbol,num))
    s=S if s0 is None else s0
    i=I if i0 is None else i0
    if mode=="point":
        l0,lv=real_input(penalty)
        if lv is None or lv<=zero:
            raise ValueError("point requires a strictly positive penalty")
        if l0 is None:
            fixed.append((L,lv))
        lam=L if l0 is None else l0
    else:
        lam=L
    # An exact shortcut with strict slack also rules out attainment at zero.
    if sv is not None and iv is not None:
        qn=one-sv
        vn=qn/rational(3)-qn*qn/rational(4)
        bound=(one-rational(2).root(2)/rational(9))*qn*qn/(rational(54)*vn)
        if iv<min(one/rational(4),bound):
            yield {"threshold":"0","disappearance":"zero","finite_maximizer_count":0,
                   "finite_quotient_maximizers":[],"positive_penalty_count":2,"axes":2,"configurations":2,
                   "nonaxis_orbits":0,"minimum_loss":(iv*vn).sexpr(),
                   "reason":"strict participation lower bound"}
            return
    if mode=="threshold" and sv is not None and iv is not None and sv==rational(sp.Rational(3,5)) and iv==rational(sp.Rational(9,10)):
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"experiments"))
        from check_unequal_three_fifths_threshold import replay
        record=replay(verbose=False)
        yield {"threshold":{"kind":"unique_real_root_value","variables":record["variables"],
                            "equations":record["equations"],"box":record["box"],
                            "value":record["threshold_value"],"enclosure":record["enclosure"]},
               "finite_maximizer_count":2,"threshold_configurations":4,"disappearance":"discontinuous",
               "reconstruction":"strong-scale=debt/B for moments normalized by the strong signal; squared weights are scale and scale*d^2; biases are scale*d*f and scale*d*(1-d+d*g)"}
        return
    if sv is not None and iv is not None and mode=="threshold":
        qn=one-sv
        if qn<=one/rational(2**56) and one/rational(2)<=iv/qn<=one:
            from sparse_threshold_chart import chart,coords,z,k
            target,n,d=chart()
            P=sp.cancel(target+z*n/d)
            kn=iv/qn
            # The unique real gradient root in the box is an exact algebraic
            # number representation. It need not be converted to a huge eliminant.
            yield {"threshold":{"kind":"unique_real_root_value","variables":list(map(str,coords)),
                       "parameters":{"z":qn.root(2).sexpr(),"k":kn.sexpr()},
                       "equations":[str(sp.fraction(sp.cancel(P.diff(u)))[0]) for u in coords],
                       "box":[["-5","5"],["-3","3"],["-1","1"],["1/5","3/5"]],
                       "value":str(z**4*P)},
                   "finite_maximizer_count":2,"disappearance":"discontinuous",
                   "reconstruction":"a=1+t*z*x, c=t^2/a, b1=t*z^2*y, b2=t*z*h, w1*w2=-t",
                   "reference":"milestone-5-finite-threshold.md"}
            return
    if mode=="point" and sv is not None and iv is not None:
        qn=one-sv
        if lv>=iv*(qn/rational(3)-qn*qn/rational(4)):
            yield {"axes":4 if iv==one else 2,"configurations":4 if iv==one else 2,"nonaxis":[],
                   "nonaxis_orbits":0,"minimum_loss":(iv*(qn/rational(3)-qn*qn/rational(4))).sexpr()}
            return
    shared=[z for z,n in fixed+varying]
    if mode!="point":
        shared.append(L)
    if mode!="threshold":
        shared.append(U)
    order=tuple(shared)+shape_order()
    D,cases=build(s,i,mode,lam)
    m=len(shared)
    local=[]
    base={sp.sympify(p) for p in (s,1-s,i,1-i,lam)}
    if mode!="threshold":
        base.add(U-D)
    for case_index,case in enumerate(cases,1):
        # Refine by magnitude ordering as well as activation corners. Without
        # this cut a sample's weight ordering need not label its whole cell.
        polys=[p for p,rel in case.tests]+[case.boundary,R-1]
        with stage('chamber_projection',chamber=list(case.codes),index=case_index,total=len(cases)):
            lev=descend(polys,order,m-1)
        base.update(lev.pop(m-1))
        local.append(lev)
    with stage('common_projection',input_polynomials=len(base)):
        common=descend(base,shared,len(fixed))
    def walk(point,path,descriptions):
        emit('base_lift',depth=len(point),cell_indices=path)
        j=len(point)
        sm=sv if sv is not None else (point[shared.index(S)] if S in shared[:j] else None)
        im=iv if iv is not None else (point[shared.index(I)] if I in shared[:j] else None)
        if sm is not None and not zero<sm<one or im is not None and not zero<im<=one:
            return
        if L in shared[:j] and (point[shared.index(L)]<zero or
                                 (mode=="ray" and point[shared.index(L)]==zero)):
            return
        if j==m-1:
            def at(pt):
                values=[shape_fiber(c,lv,order,pt,mode) for c,lv in zip(cases,local)]
                return any(a for a,_,_ in values),sum(n for _,n,_ in values),[v for _,_,w in values for v in w]
            info={"cells":path,"base_cells":descriptions,"base_sample":[x.sexpr() for x in point]}
            if mode=="threshold":
                for idx,level,section in cells(common[j],order[:j+1],point):
                    if level<zero:
                        continue
                    above,count,rows=at(point+(level,))
                    if not above:
                        if not section:
                            raise ArithmeticError("threshold must be a section")
                        yield {**info,"threshold":level.sexpr(),"threshold_section":idx,
                               "finite_maximizer_count":encoded_count(count),"finite_quotient_maximizers":rows,
                               "disappearance":("zero" if level==zero else "discontinuous" if count else "continuous")}
                        return
                raise ArithmeticError("no finite threshold")
            # Highest attainable gain including the axis. The fibers are
            # compact at a global winner; its highest attainable gain is a section.
            axis=value(D,order[:j],point) if j else rational(D)
            for idx,g,section in reversed(cells(common[j],order[:j+1],point)):
                if g<axis:
                    break
                _,count,rows=at(point+(g,))
                axes=(4 if im==one else 2) if g==axis else 0
                if count or axes:
                    if not section:
                        raise ArithmeticError("attained largest gain must be a section")
                    yield {**info,"gain_section":idx,"gain":g.sexpr(),"axes":axes,
                           "minimum_loss":((value((1+i)*(1-s)/3,order[:j],point) if j else rational((1+i)*(1-s)/3))-g).sexpr(),
                           "nonaxis_orbits":encoded_count(count/2 if count==float('inf') else count//2),
                           "configurations":encoded_count(count+axes),"nonaxis":rows}
                    return
            raise ArithmeticError("axis section missing")
        stack=cells(common[j],order[:j+1],point)
        for n,(idx,pt,section) in enumerate(stack):
            desc={"variable":str(shared[j]),"index":idx}
            if section:
                desc["section"]=pt.sexpr()
                desc["section_equations"]=[str(p) for p in common[j]
                    if any(pt==root for root in roots(p,order[:j+1],point))]
            else:
                desc["open_interval"]=[stack[n-1][1].sexpr() if n else "-infinity",
                                       stack[n+1][1].sexpr() if n+1<len(stack) else "+infinity"]
            yield from walk(point+(pt,),path+[idx],descriptions+[desc])
    yield from walk(tuple(n for sym,n in fixed),[],[])


def algebraic_text(n):
    if n.is_rational():
        return str(n.as_fraction())
    from z3 import AlgebraicNumRef
    poly=list(reversed([c.as_long() for c in AlgebraicNumRef(n.ast,n.ctx).poly()]))
    return json.dumps([poly,AlgebraicNumRef(n.ast,n.ctx).index()])


def read_value(text):
    from z3 import Real, parse_smt2_string, simplify
    dummy=Real("exact_result")
    eq=parse_smt2_string(f"(assert (= exact_result {text}))",decls={"exact_result":dummy})[0]
    return Numeral(simplify(eq.arg(1)))


def run(sarg,iarg,mode,penalty=None):
    _,importance=real_input(iarg)
    if importance is None or importance<=rational(1):
        yield from normalized_run(sarg,iarg,mode,penalty)
        return
    normalized_penalty=None
    if mode=="point":
        _,level=real_input(penalty)
        normalized_penalty=algebraic_text(level/importance)
    for row in normalized_run(sarg,algebraic_text(rational(1)/importance),mode,normalized_penalty):
        if "threshold" in row:
            if isinstance(row["threshold"],dict):
                row["threshold"]["value_multiplier"]=importance.sexpr()
            else:
                row["threshold"]=(importance*read_value(row["threshold"])).sexpr()
        if "gain" in row:
            row["gain"]=(importance*read_value(row["gain"])).sexpr()
        if "minimum_loss" in row:
            row["minimum_loss"]=(importance*read_value(row["minimum_loss"])).sexpr()
        if mode=="ray" and "base_sample" in row:
            row["physical_penalty"]=(importance*read_value(row["base_sample"][-1])).sexpr()
        for cell in row.get("base_cells",[]):
            if cell["variable"]==str(L):
                if "section" in cell:
                    cell["physical_section"]=(importance*read_value(cell["section"])).sexpr()
                else:
                    cell["physical_open_interval"]=[v if v.endswith("infinity") else
                        (importance*read_value(v)).sexpr() for v in cell["open_interval"]]
        for item in row.get("nonaxis",row.get("finite_quotient_maximizers",[])):
            for key in ("sample_squared_weights","sample_biases"):
                item[key]=list(reversed(item[key]))
            if item.get("strong_feature") in (1,2):
                item["strong_feature"]=3-item["strong_feature"]
            item["physical_codes"]=list(reversed(item["codes"]))
            if "interfaces" in item:
                item["physical_interfaces"]=list(reversed(item["interfaces"]))
        row["orientation"]="physical weight and bias sample arrays use original feature order; shape indices, chamber codes and root equations use swapped feature order"
        yield row


def participation(sarg):
    """Critical normalized importance for a fixed algebraic sparsity."""
    _,sv=real_input(sarg)
    zero,one=rational(0),rational(1)
    if sv is None or not zero<sv<one:
        raise ValueError("participation requires a fixed interior sparsity")
    qn=one-sv
    if qn<=one/rational(2**60):
        from sparse_threshold_chart import chart,coords,z,k
        target,n,d=chart()
        P=sp.cancel(target+z*n/d)
        polys=[sp.fraction(sp.cancel(P.diff(u)))[0] for u in coords]
        polys.append(sp.fraction(P)[0])
        return {"kind":"unique_physical_root_value","variables":list(map(str,(*coords,k))),
                "parameters":{"z":qn.root(2).sexpr()},
                "equations":list(map(str,polys)),
                "box":[["-5","5"],["-3","3"],["-1","1"],["1/5","7/10"],["2/5","1/2"]],
                "feasibility":["a=1+t*z*x","c=t^2/a","0<t*z^2*y<t",
                               "a+t*z^2*y>t","0<t*z*h<t-c"],
                "critical_importance":"z^2*k"}
    last=None
    for row in normalized_run(sarg,"vary","threshold"):
        if read_value(row["threshold"])>zero:
            if last is None or "section" not in last["base_cells"][-1]:
                raise ArithmeticError("critical importance should be a zero-threshold section")
            return {"critical_importance":last["base_cells"][-1]["section"],"threshold_fiber":last}
        last=row
    raise ArithmeticError("positive-threshold regime missing")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("threshold","ray","point","participation"))
    p.add_argument("S")
    p.add_argument("I",nargs="?")
    p.add_argument("--penalty")
    args=p.parse_args()
    if args.mode=="participation":
        print(json.dumps(participation(args.S)))
    else:
        if args.I is None or (args.mode=="point" and args.penalty is None):
            p.error("importance is required; point also requires --penalty")
        for row in run(args.S,args.I,args.mode,args.penalty):
            print(json.dumps(row),flush=True)
