"""Replay the stored certificate using the independent moment loss formula."""
from pathlib import Path
import sys,json
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
sys.path.insert(0,str(ROOT/'solver'))
from unified_loss import chamber_loss
from rational_interval import rational

r,b=sp.symbols('r b')
data=json.loads((ROOT/'certificates'/'symmetric-half-1-001.json').read_text())
assert data['global_network_status']=='UNRESOLVED'
all_records=data['candidates']
checked=[]
for code in ('-+--','++-+','++++'):
    L=2*chamber_loss(sp.Rational(1,2),r,-r,b,code)+r*r/50
    p=sp.fraction(sp.cancel(sp.diff(L,b)))[0]
    h=sp.fraction(sp.cancel(sp.diff(L,r)))[0]
    resultant=sp.resultant(p,h,b)
    factors=[f for f,m in sp.factor_list(resultant,r)[1] if f!=r and sp.degree(f,r)>0]
    for factor in factors:
        records=[record for record in all_records if record['chamber']==code and
                 sp.Poly(sp.sympify(record['polynomial_r'],locals={'r':r}),r).monic()==sp.Poly(factor,r).monic()]
        assert len(records)==sp.Poly(factor,r).count_roots(0,sp.oo)
        last=sp.S.Zero
        for record in sorted(records,key=lambda rec:sp.Rational(rec['r_interval'][0])):
            box=tuple(map(sp.Rational,record['r_interval']))
            assert 0<box[0]<=box[1] and box[0]>last
            assert sp.Poly(factor,r).count_roots(*box)==1
            last=box[1]
            B=sp.sympify(record['bias_rational_function'],locals={'r':r})
            basis=sp.groebner([p,h,factor],b,r,domain=sp.QQ)
            mandatory=sp.fraction(sp.cancel(b-B))[0]
            assert basis.reduce(mandatory)[1]==0
            for eq in (p,h):
                n,d=sp.fraction(sp.cancel(eq.subs(b,B)))
                assert sp.rem(n,factor,r)==0 and sp.gcd(d,factor)==1
            feasible=True
            for expr,sign in zip((B,r+B,-r+B,B),code):
                n,d=sp.fraction(sp.cancel(expr))
                if sp.rem(n,factor,r)==0: continue
                lo,hi=rational(expr,r,box)
                assert lo>0 or hi<0
                if (sign=='+') != (lo>0): feasible=False
            assert feasible==record['feasible']
            objective=rational(L.subs(b,B),r,box)
            assert objective==tuple(map(sp.Rational,record['loss_interval']))
            if feasible: checked.append((record,objective))
assert len(checked)==1 and checked[0][0]==data['winner']
assert checked[0][1][1]<sp.Rational(5,48)
print('PASS independent moment-formula certificate replay: all positive roots, bias fibers, feasibility and objective comparisons')
print('Scope remains restricted equal-magnitude opposite-sign family; full network UNRESOLVED.')
