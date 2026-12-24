"""Exact selector controls: source-model slice, null fibers, flat maxima, false claims."""
from pathlib import Path
import sys
from unittest.mock import patch
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"solver"))
import disappearance_selector as ds
from threshold_cells import cells,rational,tower
from exact_phase_certificates import exact_F

Q=sp.Rational
s,i=Q(3,5),Q(7,8)
q=1-s
K=(1+i)*q/3
v=q/3-q*q/4
D=K-i*v
r,h,j=ds.SHAPE

def pinned(var,val):
    return [(var-val,">="),(val-var,">=")]

def model_control():
    """Keep an actual MAIS shape and optimize its physical scale against both axes."""
    bias=Q(1,4)
    vals={r:1,h:bias,j:bias}
    def obj(scale):
        return (1+i)*exact_F(s,scale,-scale,scale*bias)
    A=sp.cancel((obj(2)-2*obj(1)+K)/2)
    B=sp.cancel((K+A-obj(1))/2)
    threshold=(B*B/D-A)/2
    assert threshold>0
    assert obj(D/B)+2*threshold*(D/B)**2 == i*v
    original=ds.build
    def slice_build(s0,i0,mode,lam=ds.L):
        debt,charts=original(s0,i0,mode,lam)
        case=next(c for c in charts if c.codes==("++-+","++-+"))
        assert case.scale_numerator.subs(vals)==B
        boundary=case.boundary.subs(vals)
        selected=ds.Chamber(case.codes,pinned(r,1)+pinned(h,bias)+pinned(j,bias),
                            boundary,B,debt)
        return debt,[selected]
    with patch.object(ds,"build",slice_build):
        def rows(mode,level=None):
            return list(ds.run("3/5","7/8",mode,None if level is None else str(level)))
        result,=rows("threshold")
        assert ds.read_value(result["threshold"])==rational(threshold)
        assert result["finite_maximizer_count"]==2
        for level,n in ((threshold/2,2),(threshold,4),(threshold*Q(3,2),2)):
            row,=rows("point",level)
            assert row["configurations"]==n
            assert row["axes"]==(0 if level<threshold else 2)
        for row in rows("ray"):
            level=ds.read_value(row["base_sample"][-1])
            assert row["configurations"]==(4 if level==rational(threshold) else 2)
        # Known physical rational witness strictly refutes this proposed global upper bound.
        false=threshold/2
        assert obj(D/B)+2*false*(D/B)**2 < i*v
        assert ds.read_value(result["threshold"])!=rational(false)
    print("Independent scale integration and restricted-ray tie:",threshold,flush=True)


def degeneracies():
    u,vv=sp.symbols("u vv")
    levels=tower((u*vv*(vv-1),(vv-u)**2), (u,vv))
    roots=[n for _,n,is_section in cells(levels[0],(u,),()) if is_section]
    assert rational(0) in roots and rational(1) in roots
    assert [n for _,n,sct in cells(levels[1],(u,vv),(rational(0),)) if sct]==[rational(0),rational(1)]
    w=sp.Symbol('w')
    assert len(cells((u*w+vv,),(u,vv,w),(rational(0),rational(0))))==1
    # As r decreases to zero, the supremum 1 is never attained.
    def limcase(s0,i0,mode,lam=ds.L):
        return sp.Integer(1),[ds.Chamber(("test","test"),[(r,">")]+pinned(h,1)+pinned(j,1),
                             1-r*r-lam,sp.Integer(1),sp.Integer(1))]
    with patch.object(ds,"build",limcase):
        row,=ds.run("1/2","1/2","threshold")
        assert ds.read_value(row["threshold"])==rational(1) and row["disappearance"]=="continuous"
    def flat(s0,i0,mode,lam=ds.L):
        return sp.Integer(1),[ds.Chamber(("test","test"),[(r,">"),(1-r,">")]+pinned(h,1)+pinned(j,1),
                                  1-lam,sp.Integer(1),sp.Integer(1))]
    with patch.object(ds,"build",flat):
        row,=ds.run("1/2","1/2","threshold")
        assert row["finite_maximizer_count"]=="continuum"
    # Varying the importance across a known exact participation section
    # exercises the common base, including the cut itself.
    def critical_case(s0,i0,mode,lam=ds.L):
        return sp.Integer(1),[ds.Chamber(("test","test"),[(r,">")]+pinned(h,1)+pinned(j,1),
                             i0-sp.Rational(1,2)-(r-1)**2-lam,sp.Integer(1),sp.Integer(1))]
    with patch.object(ds,"build",critical_case):
        cutoff=ds.participation("1/2")
        assert ds.read_value(cutoff["critical_importance"])==rational(sp.Rational(1,2))
        algebraic="[[2,0,-1],2]"
        report,=ds.run("1/2",algebraic,"threshold")
        expected=ds.real_input(algebraic)[1]-rational(sp.Rational(1,2))
        assert ds.read_value(report["threshold"])==expected
    print("Degree loss, nullification, nonattainment, flat fibers and false upper bound checked.")

if __name__=="__main__":
    model_control()
    degeneracies()
