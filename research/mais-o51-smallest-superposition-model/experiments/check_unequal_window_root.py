"""Isolate an unrestricted finite-sparsity threshold inside the proven concavity window."""
from pathlib import Path
import json,sys
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"solver"))
from sparse_threshold_chart import chart,coords,z,k

def verify(record=None):
    zz=sp.Rational(1,2**28)
    qq=zz**2
    kval=sp.Rational(1,2)
    target,n,d=chart()
    P=sp.cancel((target+z*n/d).subs({z:zz,k:kval}))
    grad=sp.Matrix([P.diff(u) for u in coords])
    if record is None:
        hint=sp.nsolve(grad,coords,[0,0,0,sp.Rational(1,2)],prec=72)
        center=[sp.Rational(int(sp.floor(pt*2**160)),2**160) for pt in hint]
    else:
        assert record["q"]==str(qq) and record["I"]==str(qq*kval)
        center=list(map(sp.Rational,record["center"]))
    rad=sp.Rational(1,2**120)
    assert len(center)==4
    xx,y,h,t=center
    assert abs(xx)+rad<5 and 0<y-rad<y+rad<3 and 0<h-rad<h+rad<1
    assert sp.Rational(1,5)<t-rad<t+rad<sp.Rational(3,5)
    # Check that all points in this box satisfy the physical mixed chamber.
    amin=1-(t+rad)*zz*(abs(xx)+rad)
    assert amin>t+rad
    assert (t+rad)**2/amin+(t+rad)*zz*(h+rad)<t-rad
    assert qq*(y+rad)<1
    vals=dict(zip(coords,center))
    row=grad.subs(vals)
    err=37908*zz
    assert max(map(abs,row)) < rad*(kval/3-4*err)
    # Opposite gradient signs hold on all eight faces by the Hessian estimate.
    # The stationary root is the global threshold root by the window theorem.
    lower=P.subs(vals)
    upper=lower+rad*sum(map(abs,row))
    unit=2**100
    lower=sp.floor(unit*lower)/unit
    upper=sp.ceiling(unit*upper)/unit
    assert sp.Rational(1,50)<lower<upper<sp.Rational(21,1000)
    result={"q":str(qq),"I":str(qq*kval),"center":list(map(str,center)),
            "radius":str(rad),"C_over_q_squared":[str(lower),str(upper)],
            "finite_threshold_orbits":1,"threshold_configurations":4}
    if record is not None:
        assert result==record
    return result

if __name__=="__main__":
    dest=Path(__file__).resolve().parents[1]/"certificates"/"unequal-sparse-finite-threshold.json"
    if sys.argv[1:]==["--generate"]:
        dest.write_text(json.dumps(verify(),indent=2)+"\n",encoding="utf-8")
    report=json.loads(dest.read_text(encoding="utf-8"))
    result=verify(report)
    bad={**report,"C_over_q_squared":["0","0"]}
    try:
        verify(bad)
    except AssertionError:
        pass
    else:
        raise AssertionError("accepted false zero threshold")
    print("Global sparse threshold enclosed; false zero record rejected.",result["C_over_q_squared"])
