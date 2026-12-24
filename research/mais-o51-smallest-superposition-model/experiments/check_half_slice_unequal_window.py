"""Exact equal-magnitude exclusion and local threshold lower bound on the half slice."""
from pathlib import Path
import sys
import sympy as s
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algebraic'))
from unified_loss import chamber_moment,chamber_loss

def verify():
    S=s.Rational(1,2)
    v=s.Rational(5,48)
    lam=s.Rational(233,10000)
    a,h=s.symbols('a h',real=True)
    cases=0
    for sign in [-1,1]:
        cuts=sorted({0,-1,-sign,-1-sign})
        for lo,hi in zip([-s.oo]+cuts,cuts+[s.oo]):
            sample=hi-1 if lo==-s.oo else lo+1 if hi==s.oo else s.Rational(lo+hi,2)
            code=''.join('+' if sample+x>0 else '-' for x in (0,1,sign,1+sign))
            moment=chamber_moment(S,a,sign,h,code)
            m=moment.subs(a,1)
            cross=s.diff(moment,a).subs(a,1)/2
            # After minimizing the common positive scale over the whole real line.
            poly=s.Poly(s.cancel((s.Rational(1,3)-v)*(m+lam)-2*cross**2),h,domain=s.QQ)
            if poly.eval(sample)<=0 or (poly.degree()>0 and poly.count_roots(lo,hi)!=0):
                raise ValueError(f'Unproved strict bound in {sign,lo,hi}')
            if any(poly.eval(x)<=0 for x in [lo,hi] if x not in (-s.oo,s.oo)):
                raise ValueError('Interface bound failed')
            cases+=1
    t=s.symbols('t',positive=True)
    theta=(s.sqrt(10)-3)/2
    k=3*(S-2*theta)/4
    signal=1+k*t
    c=t*t/signal
    # Optimized near-axis path, valid for sufficiently small positive t.
    if not 0<theta<1 or not k>0:raise ValueError('Invalid slopes')
    # Expand rational chamber polynomials before substituting the algebraic slopes.
    K,H=s.symbols('K H')
    A=1+K*t
    first=chamber_loss(S,A,-t,H*t,'++-+')
    second=v*((1-t*t/A)**2+t*t)
    n,d=s.fraction(s.cancel(first+second-v))
    if s.expand(n).coeff(t,0)!=0 or s.expand(n).coeff(t,1)!=0:raise ValueError('Lower terms')
    local=s.simplify((-s.expand(n).coeff(t,2)/(2*d.subs(t,0))).subs({K:k,H:theta}))
    expected=5*s.sqrt(10)/48-s.Rational(235,768)
    if s.simplify(local-expected)!=0 or not local>lam:raise ValueError('Threshold mismatch')
    return cases,local

if __name__=='__main__':print('Verified sign intervals and local threshold:',verify())

