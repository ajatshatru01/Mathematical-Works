"""Fast exact preflight: geometric pruning, strict boundaries, unchanged charts.

No CAD projection is run. Z3 checks independently reconstructed corner signs;
the polynomial identity is the separately checkable impossibility certificate.
"""
from itertools import product
from pathlib import Path
import sys
import time
import sympy as sp
import z3
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
import disappearance_selector as ds


def geometry(codes):
    r,h,j=z3.Reals('ratio bias1 bias2')
    solver=z3.SolverFor('QF_NRA')
    solver.add(r>0,h>0,j>0)
    # Each corner for output 2 is multiplied by the strictly positive r.
    for code,corners in zip(codes,((h,h+r,h-1,h+r-1),
                                  (r*j,r*j+1,r*(j-1),r*(j-1)+1))):
        for sign,corner in zip(code,corners):
            solver.add(corner>=0 if sign=='+' else corner<0)
    return solver


def verify():
    started=time.monotonic()
    r,h,j=sp.symbols('r h j')
    A=1-h-r;B=r*(1-j)-1
    assert sp.expand(r*A+B+(r-1)**2+r*(h+j))==0
    for pair in product(ds.CODES,repeat=2):
        result=geometry(pair).check()
        assert result!=z3.unknown
        assert (result==z3.sat)==ds.geometrically_possible(pair),pair
    # A deliberately overbroad prune would reject feasible neighboring charts.
    assert geometry(('++--','++-+')).check()==z3.sat
    assert geometry(('++-+','++--')).check()==z3.sat
    # At h=j=0,r=1 the closed limiting inequalities are feasible. Strict
    # negative corners and positive biases must not be silently weakened.
    rr,hh,jj=z3.Reals('ratio bias1 bias2')
    closure=z3.SolverFor('QF_NRA')
    closure.add(rr>0,hh>=0,jj>=0,1-hh-rr>=0,rr*(1-jj)-1>=0)
    assert closure.check()==z3.sat
    closure.add(z3.Or(rr!=1,hh!=0,jj!=0))
    assert closure.check()==z3.unsat
    for mode in ('threshold','ray','point'):
        debt,reference=ds.build(sp.Rational(3,5),sp.Rational(9,10),mode,include_infeasible=True)
        newdebt,pruned=ds.build(sp.Rational(3,5),sp.Rational(9,10),mode)
        assert debt==newdebt and len(reference)==8 and len(pruned)==7
        assert pruned==[c for c in reference if c.codes!=('++--','++--')]
    print(f'PASS: nine chamber feasibility decisions, exact contradiction, boundary negative controls, and three unchanged-chart comparisons ({time.monotonic()-started:.2f}s).')


if __name__=='__main__':
    verify()
