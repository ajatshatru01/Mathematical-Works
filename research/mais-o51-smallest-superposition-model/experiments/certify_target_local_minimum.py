"""Exact full four-variable local-minimum certificate at the symmetric target."""
from pathlib import Path
import sys,json
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from rational_interval import rational,add as exact_add,mul as exact_mul
from algebraic_candidates import chamber_F

stored=json.loads((ROOT/'certificates'/'symmetric-half-1-001.json').read_text())['winner']
r,b,a,t,b1,b2=sp.symbols('r b a t b1 b2')
P=sp.sympify(stored['polynomial_r'],locals={'r':r})
B=sp.sympify(stored['bias_rational_function'],locals={'r':r})
box=tuple(map(sp.Rational,stored['r_interval']))
variables=(a,t,b1,b2)
J=chamber_F(sp.Rational(1,2),a,-t,b1,'++-+')+chamber_F(sp.Rational(1,2),t*t/a,-t,b2,'++-+')+t*t/50
sub={a:r,t:r,b1:b,b2:b}
def reduce_at_root(expr):
    num,den=sp.fraction(sp.cancel(expr.subs(b,B)))
    assert sp.gcd(den,P)==1
    return sp.rem(num,P,r)/sp.rem(den,P,r)
for x in variables:
    gradient=reduce_at_root(sp.diff(J,x).subs(sub))
    assert gradient==0
def outward(interval):
    grid=sp.Integer(2)**100
    return sp.floor(interval[0]*grid)/grid,sp.ceiling(interval[1]*grid)/grid
def add(x,y): return outward(exact_add(x,y))
def mul(x,y): return outward(exact_mul(x,y))
H=[[outward(rational(reduce_at_root(sp.diff(J,x,y).subs(sub)),r,box)) for y in variables] for x in variables]

def neg(x): return (-x[1],-x[0])
def div(x,y):
    assert y[0]>0
    return mul(x,(1/y[1],1/y[0]))
# Interval LDL^T: positive pivots certify positive definiteness at the algebraic root.
L=[[(sp.S.Zero,sp.S.Zero) for j in range(4)] for i in range(4)]
pivots=[]
for i in range(4):
    pivot=H[i][i]
    for k in range(i): pivot=add(pivot,neg(mul(mul(L[i][k],L[i][k]),pivots[k])))
    assert pivot[0]>0
    pivots.append(pivot)
    L[i][i]=(sp.S.One,sp.S.One)
    for j in range(i+1,4):
        entry=H[j][i]
        for k in range(i): entry=add(entry,neg(mul(mul(L[j][k],L[i][k]),pivots[k])))
        L[j][i]=div(entry,pivot)
# The point is in the strict chamber interior, so the full loss is smooth nearby.
assert rational(B,r,box)[0]>0 and rational(r-B,r,box)[0]>0
record={'status':'EXACT_COMPUTATIONAL_CERTIFICATE','scope':'strict full-network local minimum, modulo discrete simultaneous weight sign reversal',
        'global_status':'UNRESOLVED','variables':list(map(str,variables)),'interval_rounding':'exact outward dyadic rounding to grid 2^-100',
        'gradient':'exactly zero modulo the defining polynomial','positive_ldl_pivots':[[str(v) for v in p] for p in pivots]}
if '--check-only' not in sys.argv:
    (ROOT/'certificates'/'target-full-local-minimum.json').write_text(json.dumps(record,indent=2)+'\n')
print('PASS: all four exact gradient equations and positive-definite full Hessian')
print('Pivot intervals (decimal display only):',[(float(lo),float(hi)) for lo,hi in pivots])
print('Global comparison remains UNRESOLVED.')
