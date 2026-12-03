"""Unoriented compact domain for S=4/5,I=5,lambda=1/100."""
from pathlib import Path
from fractions import Fraction as Q
import json,sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss
UPPER=Q(6478,125000)
WINDOW=(Q(1,32),Q(2),Q(1,32),Q(32))


def verify():
    cert=json.loads((ROOT/'certificates/unequal-four-fifths-root-box.json').read_text())
    a,t,b1,b2=[sum(map(sp.Rational,pair))/2 for pair in cert['box']]
    value=sp.cancel(chamber_loss(sp.Rational(4,5),a,-t,b1,'++--')+
          5*chamber_loss(sp.Rational(4,5),t*t/a,-t,b2,'++-+')+t*t/50)
    if not value<sp.Rational(UPPER)<sp.Rational(17,300):raise ValueError('No sub-axis witness')
    v=Q(17,300)
    # If t is small, min(a,c)<=t; the corresponding importance is >=1.
    if not v*(1-WINDOW[0])**2>UPPER:raise ValueError('Small t exclusion failed')
    if not WINDOW[1]**2/50>UPPER:raise ValueError('Large t exclusion failed')
    if not v*(1-WINDOW[2])**2>UPPER:raise ValueError('Small a exclusion failed')
    if not Q(1,15)*(WINDOW[3]-1)**2/(WINDOW[3]+1)**2>UPPER:raise ValueError('Large a exclusion failed')
    return {'window':list(map(str,WINDOW)),'upper':str(UPPER),
            'scope':'Both signs and both feature orientations; no feature-swap identification'}


if __name__=='__main__':print(json.dumps(verify(),indent=2))
