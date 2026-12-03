"""Exact Sturm certificate excluding a whole competing target family."""
from pathlib import Path
import json
import sympy as sp
c=sp.symbols('c')
Amax=(1-c)**2/(9*c)
P=910*c**4-2020*c**3+1401*c**2-220*c+10
assert sp.cancel(810*c*c*((1-Amax)**2+(1-c)**2+Amax*c-sp.Rational(9,10))-P)==0
assert sp.Poly(P,c).count_roots(sp.Rational(1,10),1)==0
assert P.subs(c,sp.Rational(1,10))==sp.Rational(81,1000)>0
chain=sp.sturm(P,c)
def variations(x):
    signs=[sp.sign(p.subs(c,x)) for p in chain]
    signs=[s for s in signs if s!=0]
    return sum(a!=b for a,b in zip(signs,signs[1:]))
assert variations(sp.Rational(1,10))==variations(1)
v=sp.Rational(5,48)
assert v*sp.Rational(9,10)==sp.Rational(3,32)
root=Path(__file__).resolve().parents[1]
sym=json.loads((root/'certificates'/'symmetric-half-1-001.json').read_text())
assert sp.Rational(sym['winner']['loss_interval'][1])<sp.Rational(3,32)
record={'status':'EXACT_COMPUTATIONAL_CERTIFICATE','polynomial':str(P),
        'interval':['1/10','1'],'sturm_chain':list(map(str,chain)),
        'endpoint_variations':[variations(sp.Rational(1,10)),variations(1)],
        'conclusion':'At S=1/2,I=1, any opposite-sign global candidate with a fully active output has objective >3/32, so cannot minimize at lambda=1/100.',
        'scope':'Bias-stationary fully active output; argument includes its boundary.'}
(root/'certificates'/'target-fully-active-exclusion.json').write_text(json.dumps(record,indent=2)+'\n')
print('PASS exact polynomial identity, Sturm chain/root count, and strict comparison against symmetric certificate')
