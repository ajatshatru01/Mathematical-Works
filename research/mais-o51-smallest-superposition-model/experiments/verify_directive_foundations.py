"""Independent moment identity, bounds and exact bias-subsolver checks."""
from pathlib import Path
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
sys.path.insert(0,str(ROOT/'solver'))
from unified_loss import chamber_loss
from compact_bounds import compact_bounds
from bias_roots import minimize_bias,exact_sign
from algebraic_candidates import chamber_F,POSITIVE_CODES,NEGATIVE_CODES

S,a,z,b=sp.symbols('S a z b',real=True)
for code in set(POSITIVE_CODES+NEGATIVE_CODES):
    difference=sp.cancel(chamber_loss(S,a,z,b,code)-chamber_F(S,a,z,b,code))
    assert difference==0,code
    for variable in (a,z,b):
        assert sp.diff(difference,variable)==0
print('PASS: independent M-d_a M identity matches every chamber and derivative')

# Equality on all interfaces is also ensured symbolically: changing a clipped
# corner changes only powers >=2 in F, with zero first derivatives at that corner.
bounds=compact_bounds(sp.Rational(1,2),1,sp.Rational(1,100))
assert sp.simplify(bounds['axis']-sp.Rational(5,48))==0
assert sp.simplify(bounds['t'][1]**2-sp.Rational(125,24))==0
print('PASS: exact compact bounds at milestone triple:',bounds)

for alpha,zv in [(sp.Rational(1,2),-1),(1,-1),(2,-1),(2,1),(sp.Rational(1,2),1)]:
    result=minimize_bias(sp.Rational(1,2),alpha,zv)
    assert result['status']=='EXACT_COMPUTATIONAL_CERTIFICATE'
    if zv<0: assert len(result['biases'])==1
    for bv in result['biases']:
        code=''.join('+' if exact_sign(v)>=0 else '-' for v in (bv,alpha+bv,zv+bv,alpha+zv+bv))
        derivative=sp.diff(chamber_F(sp.Rational(1,2),sp.sympify(alpha),sp.sympify(zv),b,code),b).subs(b,bv)
        assert exact_sign(derivative)==0
    print('PASS: exact bias optimization',alpha,zv,result,flush=True)

# Reverse stationarity follows by differentiating at a=tr,c=t/r.
t,r,I,lam,D1,D2,E1,E2=sp.symbols('t r I lam D1 D2 E1 E2',nonzero=True)
dr=t*D1-I*t*D2/r**2
dt=r*D1+I*D2/r+E1+I*E2+4*lam*t
assert sp.expand(r*dr-(t*r*D1-I*t/r*D2))==0
Istar=r**2*D1/D2
lamstar=-(2*t*r*D1+t*(E1+Istar*E2))/(4*t**2)
assert sp.cancel(dr.subs(I,Istar))==0
assert sp.cancel(dt.subs({I:Istar,lam:lamstar}))==0
print('PASS: reverse stationary parameter identities')
