"""Exact compact search window for S=1/3,I=1,lambda=3987/1000000."""
from pathlib import Path
from fractions import Fraction as Q
import json
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss

UPPER=Q('21898388051479037/200000000000000000')
WINDOW=tuple(map(Q,['1/256', '4', '1/256', '6']))


def verify():
    cert=json.loads((ROOT/'certificates/third-3987-root-box.json').read_text())
    A,T,B1,B2=[sum(map(sp.Rational,pair))/2 for pair in cert['box']]
    if not A>0 or not T>0:raise ValueError('Invalid rational witness')
    losses=[]
    for alpha,bias in ((A,B1),(T*T/A,B2)):
        code=''.join('+' if c>=0 else '-' for c in (bias,alpha+bias,-T+bias,alpha-T+bias))
        losses.append(chamber_loss(sp.Rational(1,3),alpha,-T,bias,code))
    value=sp.cancel(sum(losses)+sp.Rational(3987,500000)*T*T)
    U=sp.Rational(UPPER);v=sp.Rational(1,9)
    if not value<U<v:raise ValueError('No strict sub-axis witness')
    # Orient a=max(w1^2,w2^2)>=t by equal-importance feature swap.
    # For t<=t0, c=t^2/a<=t<=t0<1, so F(c,z,b)>=v*(1-t0)^2.
    t0,t1,_,a1=map(sp.Rational,WINDOW)
    if not v*(1-t0)**2>U:raise ValueError('Small-interference exclusion failed')
    if not sp.Rational(3987,500000)*t1*t1>U:raise ValueError('Large-interference exclusion failed')
    if not sp.Rational(2,9)*(a1-1)**2/(a1+1)**2>U:
        raise ValueError('Large-signal scalar exclusion failed')
    return {'window':list(map(str,WINDOW)),'witness_loss':str(value),'upper':str(UPPER),
            'scope':'Both interference signs and arbitrary biases; equal-importance orientation a>=t'}


if __name__=='__main__':print(json.dumps(verify(),indent=2))
