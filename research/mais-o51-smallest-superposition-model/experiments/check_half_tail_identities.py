"""Independently reconstruct the leading tail quadratics used in the slice proof."""
from pathlib import Path
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss

def verify():
    Q=sp.Rational
    k,h,t=sp.symbols('k h t')
    a=1+k*t
    v=Q(5,48)
    theta=(sp.sqrt(10)-3)/2
    k0=3*(Q(1,2)-2*h)/4
    u=5*sp.sqrt(10)/48-Q(235,768)
    for code in ['-+-+','++-+']:
        first=chamber_loss(Q(1,2),a,-t,h*t,code)
        ratio=sp.cancel((first+v*((1-t*t/a)**2+t*t)-v)/t**2)
        lead=ratio.subs(t,0); red=sp.expand(lead.subs(k,k0))
        assert sp.simplify(lead-red-(k-k0)**2/6)==0
        derivative=sp.Poly(sp.diff(red,h),h)
        if code=='-+-+':
            assert derivative.eval(0)<0 and derivative.count_roots(-2,0)==0
        else:
            assert sp.simplify(derivative.eval(theta))==0
            assert derivative.count_roots(0,1)==1 and derivative.eval(0)<0<derivative.eval(1)
            assert sp.simplify(red.subs(h,theta)+2*u)==0
            assert Q(0.2)<k0.subs(h,theta)<Q(0.28) and Q(0.06)<theta<Q(0.11)
    print('Tail square identities, signs, endpoint and interior slopes verified.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    verify()
