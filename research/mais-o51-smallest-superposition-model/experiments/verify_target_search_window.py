"""Exact witness and analytic exclusion constants; no floating point."""
from pathlib import Path
import sys
import sympy as sp
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'algebraic'))
from unified_loss import chamber_loss
R = sp.Rational
r, b = R(39,50), R(7,48)
assert 0 < b < r
loss = 2*chamber_loss(R(1,2),r,-r,b,'++-+') + R(1,50)*r*r
upper = R(91,1000)
assert loss < upper < R(5,48)
lo, hi = R(13,200), R(107,50)
assert R(5,48)*(1-lo)**2 > upper
assert R(1,50)*hi**2 > upper
print('PASS rational feasible objective:', loss)
print('PASS every target global minimizer satisfies 13/200 < |w1*w2| < 107/50')
