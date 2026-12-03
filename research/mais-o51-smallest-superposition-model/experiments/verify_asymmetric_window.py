"""Exact compact search window for S=1/5,I=1,lambda=1/200."""
from pathlib import Path
from fractions import Fraction as Q
import json
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss

UPPER=Q(106593,1000000)
WINDOW=(Q(1,10000),Q(33,10),Q(1,10000),Q(5))


def verify():
    cert=json.loads((ROOT/'certificates/asymmetric-fifth-root-box.json').read_text())
    A,T,B1,B2=[sum(map(sp.Rational,pair))/2 for pair in cert['box']]
    if not A>0 or not T>0:raise ValueError('Invalid rational witness')
    losses=[]
    for alpha,bias in ((A,B1),(T*T/A,B2)):
        code=''.join('+' if c>=0 else '-' for c in (bias,alpha+bias,-T+bias,alpha-T+bias))
        losses.append(chamber_loss(sp.Rational(1,5),alpha,-T,bias,code))
    value=sp.cancel(sum(losses)+T*T/100)
    U=sp.Rational(UPPER);v=sp.Rational(8,75)
    if not value<U<v:raise ValueError('No strict sub-axis witness')
    # Orient a=max(w1^2,w2^2)>=t by equal-importance feature swap.
    # For t<=t0, c=t^2/a<=t<=t0<1, so F(c,z,b)>=v*(1-t0)^2.
    t0,t1,_,a1=map(sp.Rational,WINDOW)
    if not v*(1-t0)**2>U:raise ValueError('Small-interference exclusion failed')
    if not t1*t1/100>U:raise ValueError('Large-interference exclusion failed')
    if not sp.Rational(4,15)*(a1-1)**2/(a1+1)**2>U:
        raise ValueError('Large-signal scalar exclusion failed')
    return {'window':list(map(str,WINDOW)),'witness_loss':str(value),'upper':str(UPPER),
            'scope':'Both interference signs and arbitrary biases; equal-importance orientation a>=t'}


if __name__=='__main__':print(json.dumps(verify(),indent=2))
