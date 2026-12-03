from pathlib import Path
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from scale_reduction import shape_system,S,I,lam,r,d1,d2,t,SHAPE
from algebraic_candidates import all_codes,chamber_F

parameters={S:sp.Rational(1,2),I:1,lam:sp.Rational(1,100)}
count=0
for sign,c1,c2 in all_codes():
    if c1=='----' and c2=='----':
        # C=0: all outputs are dead, so the positive stationary scale does not exist.
        continue
    # Exact all-code scaling check at rational shapes. Universal homogeneity
    # is proved separately; this avoids expanding 70 high-degree quotients.
    original=chamber_F(sp.Rational(1,2),2*t,sign*t,t/3,c1)+chamber_F(sp.Rational(1,2),t/2,sign*t,t/4,c2)+t*t/50
    poly=sp.Poly(sp.cancel(original),t)
    assert poly.degree()<=2 and poly.coeff_monomial(1)==sp.Rational(1,3)
    count+=1
B,C,K,x=sp.symbols('B C K x')
assert sp.expand(K-2*t*C+t*t*B-(K-C*C/B+B*(t-C/B)**2))==0
cf,bf=sp.Function('C')(x),sp.Function('B')(x)
assert sp.simplify(sp.diff(-cf**2/bf,x)+cf*(2*sp.diff(cf,x)*bf-cf*sp.diff(bf,x))/bf**2)==0
print('PASS exact scaling checks for',count,'code pairs and universal completed-square/quotient derivative identities')
