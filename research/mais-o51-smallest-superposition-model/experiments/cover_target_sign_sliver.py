"""Bounded exact Bernstein covering attempt for the S=1/2 same-sign sliver.

Coverage success is a polynomial infeasibility certificate. Timeout/uncovered
boxes remain UNRESOLVED. All arithmetic and midpoint witnesses are rational.
"""
from pathlib import Path
import json,time,math
import sympy as sp
from algebraic_candidates import chamber_F

ROOT=Path(__file__).resolve().parents[1]
A,x,y,k,u,v=sp.symbols('A x y k u v')
q=sp.Rational(1,2)
fp=sp.cancel(chamber_F(1-q,A,A*y,-A*x,'-+++')).expand()
U=3*y-sp.Rational(3,2)*y*x**2-x**3/2
V=3*y*(1+y)-9*y*x+sp.Rational(3,2)*x**2*(y+1)+x**3/2
assert sp.cancel(sp.diff(fp,x).subs(A,U/V))==0
R=(2*x-y*q)*(U+V)-2*U
signal=A*sp.diff(fp,A)-y*sp.diff(fp,y)  # bias stationarity removes x*fp_x
gap=sp.Rational(5,48)-fp
def eliminate(expr):
    pp=sp.Poly(sp.cancel(12*y*expr),A)
    return sp.expand(sum(coef*U**power[0]*V**(2-power[0]) for power,coef in pp.terms()))
raw=[R,-eliminate(signal),eliminate(gap)]
polys=[]
for expr in raw:
    expr=sp.Poly(sp.expand(expr.subs(y,x*(1+3*k))),x,k)
    power=min(powers[0] for powers,coef in expr.terms())
    polys.append(sp.Poly(sp.cancel(expr.as_expr()/x**power),x,k))

def bound(poly,box):
    xl,xh,kl,kh=box
    mapped=sp.Poly(poly.as_expr().subs({x:xl+(xh-xl)*u,k:kl+(kh-kl)*v},simultaneous=True).expand(),u,v)
    n,m=mapped.degree(u),mapped.degree(v)
    coeff=dict(mapped.terms())
    vals=[]
    for i in range(n+1):
        for j in range(m+1):
            vals.append(sum(coef*sp.Rational(math.comb(i,p),math.comb(n,p))*sp.Rational(math.comb(j,qq),math.comb(m,qq))
                            for (p,qq),coef in coeff.items() if p<=i and qq<=j))
    return min(vals),max(vals)

start=time.monotonic()
pending=[(sp.S.Zero,sp.S.One,sp.S.Zero,sp.S.One)]
leaves=[]
visited=0
status='UNRESOLVED'
while pending and visited<3000 and time.monotonic()-start<60:
    box=pending.pop()
    visited+=1
    excluded=False
    for index,poly in enumerate(polys):
        lower,upper=bound(poly,box)
        if upper<=0:
            leaves.append({'box':list(map(str,box)),'polynomial':index,'upper':str(upper)})
            excluded=True
            break
    if excluded: continue
    xl,xh,kl,kh=box
    center={x:(xl+xh)/2,k:(kl+kh)/2}
    if all(poly.as_expr().subs(center)>0 for poly in polys):
        status='EXACT_WITNESS'
        leaves.append({'counterexample_to_cover_hypothesis':{str(z):str(value) for z,value in center.items()}})
        break
    if xh-xl>=kh-kl:
        mid=(xl+xh)/2
        pending.extend([(xl,mid,kl,kh),(mid,xh,kl,kh)])
    else:
        mid=(kl+kh)/2
        pending.extend([(xl,xh,kl,mid),(xl,xh,mid,kh)])
if not pending and status=='UNRESOLVED': status='EXACT_COMPUTATIONAL_CERTIFICATE'
record={'status':status,'visited':visited,'seconds':time.monotonic()-start,
        'polynomials':list(map(lambda p:str(p.as_expr()),polys)),
        'excluded_leaves':leaves,'uncovered_boxes':[list(map(str,box)) for box in pending],
        'scope':'Infeasibility of residual midpoint, negative signal derivative, and loss below v after exact bias stationarity at S=1/2.'}
(ROOT/'certificates'/'target-sign-sliver-cover.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:v for k,v in record.items() if k not in ('polynomials','excluded_leaves','uncovered_boxes')}))
print('leaves',len(leaves),'uncovered',len(pending))
