"""Exact small-t exclusion at the optimized half-slice local threshold."""
from pathlib import Path
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from rational_bernstein import coefficients,bisect
from unified_loss import chamber_loss

def verify():
    Q=sp.Rational
    v=Q(5,48);tau=Q(1,40);lower=Q('0.0234143396')
    u=5*sp.sqrt(10)/48-Q(235,768)
    K=8*v/3
    checks=[u-lower,v/16+v*(1-tau)**2-v,Q(1,486)+v*(1-4*tau**2/5)**2-v,
            16-K/v,16-K*243/8,1-K,Q(1,96)-K*tau**2,4-8*K,
            (1-4*tau**2/3)/4-3*tau/4,Q(3,5)-16*tau**2/9,1-10*tau]
    if not all(e>0 for e in checks):raise ValueError('Localization inequality')
    k,h,t=sp.symbols('k h t');a=1+k*t;c=t*t/a
    for sign,code,lo,hi in [(-1,'-+-+',-5,0),(-1,'++-+',0,1),(-1,'++++',1,2),
                            (1,'-+-+',-5,-1),(1,'-+++',-1,0),(1,'++++',0,2)]:
        R=sp.cancel((chamber_loss(Q(1,2),a,sign*t,h*t,code)+v*((1-c)**2+t*t)-v)/t**2)
        raw=sp.Poly(sp.cancel(a**3*(R+2*lower)),k,h,t)
        box=[(-4,4),(lo,hi),(0,tau)]
        d,b=coefficients(raw,box)
        alt=None
        if code=='++-+':
            # R(0)+2u>=0 by the optimized local quadratic proof.
            rem=sp.Poly(sp.cancel(a**3*(R-R.subs(t,0))/t),k,h,t)
            alt=coefficients(rem,box)
        def check(base,extra,depth):
            if min(base.values())>0 or extra is not None and min(extra.values())>0:return 1
            if depth>=30:raise ValueError('Unresolved slope box')
            axis=depth%2
            children=bisect(d,base,axis)
            other=bisect(alt[0],extra,axis) if extra is not None else (None,None)
            return sum(check(x,y,depth+1) for x,y in zip(children,other))
        print(sign,code,check(b,alt[1] if alt else None,0))
if __name__=='__main__':verify()
