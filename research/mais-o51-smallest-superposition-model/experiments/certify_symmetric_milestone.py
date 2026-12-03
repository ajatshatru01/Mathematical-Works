"""Certify the entire equal-magnitude opposite-sign family at the first triple.

This does NOT certify optimality against asymmetric or same-sign weights.
Generates an exact root-isolation and feasibility certificate, with all candidates.
"""
from pathlib import Path
import json
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from rational_interval import rational,polynomial
from algebraic_candidates import chamber_F

r,b=sp.symbols('r b')
axis=sp.Rational(5,48)
records=[]
winners=[]
for code in ('-+--','++-+','++++'):
    loss=2*chamber_F(sp.Rational(1,2),r,-r,b,code)+r**2/50
    p=sp.fraction(sp.cancel(sp.diff(loss,b)))[0]
    h=sp.fraction(sp.cancel(sp.diff(loss,r)))[0]
    resultant=sp.factor(sp.resultant(p,h,b))
    factors=[factor for factor,mult in sp.factor_list(resultant,r)[1] if factor!=r and sp.degree(factor,r)>0]
    for factor in factors:
        G=sp.groebner([p,h,factor],b,r)
        if list(G)==[1]: continue
        linear=next((g for g in G if sp.degree(g,b)==1),None)
        if linear is None: raise RuntimeError('UNRESOLVED: non-linear or continuous bias fiber')
        B=sp.cancel(-linear.subs(b,0)/sp.diff(linear,b))
        # Certify every represented real root satisfies both stationary equations.
        for equation in (p,h):
            num,den=sp.fraction(sp.cancel(equation.subs(b,B)))
            assert sp.rem(num,factor,r)==0
            assert sp.gcd(den,factor)==1
        values=sp.cancel(loss.subs(b,B))
        for box,mult in sp.polys.polytools.intervals(factor,eps=sp.Rational(1,10**30)):
            if box[1]<=0: continue
            assert box[0]>0
            # Feasibility checks use exact interval signs; unknown never means feasible.
            signed=[B,r+B,-r+B,B]
            feasible=True
            signs=[]
            for expr,sign in zip(signed,code):
                nn,dd=sp.fraction(sp.cancel(expr))
                zero=sp.rem(nn,factor,r)==0
                interval=rational(expr,r,box)
                if zero: signs.append('zero'); continue
                if interval[0]>0: actual='+'
                elif interval[1]<0: actual='-'
                else: raise RuntimeError('UNRESOLVED: refine feasibility interval')
                signs.append(actual)
                if sign!=actual: feasible=False
            objective=rational(values,r,box)
            record={'chamber':code,'polynomial_r':str(factor),'r_interval':list(map(str,box)),
                    'bias_rational_function':str(B),'corner_signs':signs,'feasible':feasible,
                    'loss_interval':list(map(str,objective))}
            records.append(record)
            if feasible: winners.append((record,objective))
assert winners
best=min(winners,key=lambda item:item[1][1])
for candidate,interval in winners:
    if candidate is not best[0]:
        assert best[1][1]<interval[0], 'UNRESOLVED: overlapping values or coexistence'
assert best[1][1]<axis
result={'status':'EXACT_COMPUTATIONAL_CERTIFICATE','scope':'w2=-w1, arbitrary biases; S=1/2,I=1,lambda=1/100',
        'global_network_status':'UNRESOLVED','axis_value':str(axis),'candidates':records,'winner':best[0],
        'proof':'Opposite-sign bias uniqueness forces b1=b2. Stationarity on three closed nondead chambers; r=0 has loss 5/24; dead-output plateau has no r>0 stationary point. Resultants plus rational back-substitution enumerate every positive r stationary root; exact intervals certify feasibility and strict comparisons.'}
out=ROOT/'certificates'/'symmetric-half-1-001.json'
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print('CERTIFIED restricted-family minimizer; global network comparison UNRESOLVED')
print('Feasible stationary roots:',len(winners),'total positive candidate roots:',len(records))
print('r interval:',best[0]['r_interval'])
print('loss interval (display decimals):',*[str(sp.N(v,15)) for v in best[1]])
print('Certificate:',out)
