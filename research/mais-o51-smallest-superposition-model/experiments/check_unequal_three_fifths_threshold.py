"""Independent finite cover at S=3/5, I=9/10. Optimize scale before covering."""
from functools import lru_cache
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit,pieces
from check_symmetric_threshold_band import cover
VARS=(d,f,g)
ss=Q(3,5)
ii=Q(9,10)
def poly(expr):
    return sp.Poly(expr,*VARS)
@lru_cache(maxsize=1)
def systems():
    rows={}
    for m,n in ((1,ii),(ii,1)):
        ca,A,B=next(x for x in pieces(-1,1,f) if x[0]=="++-+")
        for cb,Aw,Bw in pieces(-1,d*d,g):
            if cb not in ("++-+","++--","++++"):
                continue
            A0,B0=(m*A+n*Aw).subs(s,ss),(m*B+n*Bw).subs(s,ss)
            debt=(((m+n)*q/3+n*(v-q/3)*int(cb=="++++"))-ii*v).subs(s,ss)
            rows[m,cb]=sp.cancel((B0**2/debt-A0)/2)
    return rows

def without_axis_factor(p):
    while p and p.rem(poly(d)).is_zero:
        p=p.exquo(poly(d))
    return p

center=tuple(map(Q,(".77960145",".13951039",".03286688")))
box=[(u-Q(".001"),u+Q(".001")) for u in center]

def verify(record=None,verbose=True):
    report=print if verbose else lambda *args,**kwargs:None
    sysrows=systems()
    key=(1,"++-+")
    objective=sp.cancel(sysrows[key]/d**2)
    sub=dict(zip(VARS,center))
    lower=objective.subs(sub)
    assert all(0<lo<hi<1 for lo,hi in box)
    for label,N in sysrows.items():
        gap=without_axis_factor(poly(lower*d**2-N))
        if label!=key:
            report("excluded branch",label,cover([gap],[unit]*3),flush=True)
            continue
        # Global stationarity at positive d; denominator d^3>0.
        eq=sp.Matrix([d*N.diff(d)-2*N,N.diff(f),N.diff(g)])
        eq=eq.jacobian(VARS).subs(sub).inv()*eq
        tests=[gap]+[poly(sign*u) for u in eq for sign in (-1,1)]
        region=[unit]*3
        for axis,(lo,hi) in enumerate(box):
            for part in [(0,lo),(hi,1)]:
                dom=region.copy();dom[axis]=tuple(map(Q,part))
                report("outside root box",axis,cover(tests,dom),flush=True)
            region[axis]=lo,hi
    # Congruence by a rational basis diagonalizing the center Hessian.
    # Use polynomial entries of -d^4 Hessian, removing no physical zeros.
    mat=(-d**4*sp.hessian(objective,VARS)).applyfunc(sp.cancel)
    L,diag=mat.subs(sub).LDLdecomposition(hermitian=False)
    inv=L.inv()
    M=inv*mat*inv.T
    from itertools import product
    for idx in range(3):
        others=[j for j in range(3) if j!=idx]
        for signs in product((-1,1),repeat=2):
            dominance=M[idx,idx]+sum(v*M[idx,j] for j,v in zip(others,signs))
            cover([poly(dominance)],box)
    # Unique root in the open box by attainment, exclusion and strict concavity.
    # A high-precision point is only a hint; exact feasibility and a supporting
    # tangent give an independent rational enclosure of the global value.
    grad=sp.Matrix([objective.diff(var) for var in VARS])
    if record is None:
        hint=sp.nsolve(grad,VARS,center,prec=65)
        pt=[Q(int(sp.floor(v*10**40)),10**40) for v in hint]
    else:
        pt=list(map(Q,record["tangent_point"]))
    assert all(lo<v<hi for v,(lo,hi) in zip(pt,box))
    at=dict(zip(VARS,pt))
    val=objective.subs(at)
    upper=val+sum(abs(v)*(hi-lo) for v,(lo,hi) in zip(grad.subs(at),box))
    denom=10**24
    low=sp.floor(val*denom)/denom
    high=sp.ceiling(upper*denom)/denom
    assert Q(".0269")<low<high<Q(".027")
    assert high-low<=Q(2,denom)
    result={"S":str(ss),"I":str(ii),"strong_feature":1,"chambers":["++-+","++-+"],
            "box":[[str(lo),str(hi)] for lo,hi in box],"variables":list(map(str,VARS)),
            "tangent_point":list(map(str,pt)),"enclosure":[str(low),str(high)],
            "equations":[str(sp.fraction(sp.cancel(e))[0]) for e in grad],
            "threshold_value":str(objective),"threshold_configurations":4}
    # The feasible lower trial alone disproves a proposed threshold of .0269.
    assert lower>Q(".0269")
    if record is not None:
        assert result==record
    report("global threshold enclosure",low,high,flush=True)
    return result


def replay(verbose=True):
    import json
    from pathlib import Path
    path=Path(__file__).resolve().parents[1]/"certificates"/"unequal-three-fifths-threshold.json"
    return verify(json.loads(path.read_text(encoding="utf-8")),verbose=verbose)


if __name__=="__main__":
    import sys,json
    from pathlib import Path
    if sys.argv[1:]==["--generate"]:
        path=Path(__file__).resolve().parents[1]/"certificates"/"unequal-three-fifths-threshold.json"
        path.write_text(json.dumps(verify(),indent=2)+"\n",encoding="utf-8")
    else:
        replay()
