"""Independent moment-formula reconstruction and Bernstein-cover replay."""
from pathlib import Path
import sys,json,math
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss

A,x,y,k,u,v=sp.symbols('A x y k u v')
record=json.loads((ROOT/'certificates'/'target-sign-sliver-cover.json').read_text())
assert record['status']=='EXACT_COMPUTATIONAL_CERTIFICATE' and not record['uncovered_boxes']
F=sp.cancel(chamber_loss(sp.Rational(1,2),A,A*y,-A*x,'-+++')).expand()
U=3*y-sp.Rational(3,2)*y*x*x-x**3/2
V=3*y*(1+y)-9*y*x+sp.Rational(3,2)*x*x*(y+1)+x**3/2
assert sp.cancel(sp.diff(F,x).subs(A,U/V))==0
def normalize(expr):
    pp=sp.Poly(sp.expand(expr.subs(y,x*(1+3*k))),x,k)
    power=min(mon[0] for mon,coefficient in pp.terms())
    return sp.Poly(sp.cancel(pp.as_expr()/x**power),x,k)
polys={0:normalize((2*x-y/2)*(U+V)-2*U)}
lossnum=sp.Poly(sp.cancel(12*y*(sp.Rational(5,48)-F)),A)
polys[2]=normalize(sum(coef*U**mon[0]*V**(2-mon[0]) for mon,coef in lossnum.terms()))
boxes=[]
area=0
for leaf in record['excluded_leaves']:
    index=leaf['polynomial']
    assert index in (0,2)  # No signal-derivative assumption is actually needed.
    poly=polys[index]
    assert sp.expand(poly.as_expr()-sp.sympify(record['polynomials'][index],locals={'x':x,'k':k}))==0
    xl,xh,kl,kh=box=tuple(map(sp.Rational,leaf['box']))
    assert 0<=xl<xh<=1 and 0<=kl<kh<=1
    boxes.append(box)
    area+=(xh-xl)*(kh-kl)
    mapped=sp.Poly(poly.as_expr().subs({x:xl+(xh-xl)*u,k:kl+(kh-kl)*v},simultaneous=True).expand(),u,v)
    n,m=mapped.degree(u),mapped.degree(v)
    # Verify the Bernstein expansion by reconstructing the entire polynomial,
    # rather than trusting only the reported coefficient bound.
    reconstructed=0
    coefficients=[]
    for i in range(n+1):
        for j in range(m+1):
            value=sum(coef*sp.Rational(math.comb(i,p),math.comb(n,p))*sp.Rational(math.comb(j,qq),math.comb(m,qq))
                      for (p,qq),coef in mapped.terms() if p<=i and qq<=j)
            coefficients.append(value)
            reconstructed+=value*sp.binomial(n,i)*u**i*(1-u)**(n-i)*sp.binomial(m,j)*v**j*(1-v)**(m-j)
    assert sp.expand(reconstructed-mapped.as_expr())==0
    assert max(coefficients)==sp.Rational(leaf['upper'])<0
assert area==1
for i,box in enumerate(boxes):
    for other in boxes[i+1:]:
        overlap_x=min(box[1],other[1])-max(box[0],other[0])
        overlap_k=min(box[3],other[3])-max(box[2],other[2])
        assert overlap_x<=0 or overlap_k<=0
print('PASS: independent moment identities, five exact Bernstein expansions, and complete unit-square coverage')
print('Stronger certificate: midpoint sliver and F<v are incompatible with bias stationarity at S=1/2; no signal-derivative assumption needed.')
