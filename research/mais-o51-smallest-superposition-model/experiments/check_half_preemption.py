"""Strict global exclusion of equal magnitudes using an exact asymmetric witness."""
from pathlib import Path
import sys
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algebraic'))
from unified_loss import chamber_loss,chamber_moment

Q=sp.Rational
S=Q(1,2)
V=Q(5,48)
LEFT=Q('0.0232982552')
RIGHT=Q('0.0233')

def witness(lam):
    t=Q('0.00667')
    a=1+Q('0.2468')*t
    c=t*t/a
    b1=Q('0.0827')*t
    b2=(1-c+t)/4
    if not 0<b1<t<a or not b2>t:
        raise ValueError('Witness outside claimed chambers')
    return chamber_loss(S,a,-t,b1,'++-+')+chamber_loss(S,c,-t,b2,'++++')+2*lam*t*t

def compare(lam, bound):
    a,h=sp.symbols('a h',real=True)
    for sign in (-1,1):
        cuts=sorted({0,-1,-sign,-1-sign})
        for low,high in zip([-sp.oo]+cuts,cuts+[sp.oo]):
            sample=high-1 if low==-sp.oo else low+1 if high==sp.oo else Q(low+high,2)
            code=''.join('+' if sample+x>0 else '-' for x in (0,1,sign,1+sign))
            moment=chamber_moment(S,a,sign,h,code)
            second=moment.subs(a,1)
            cross=sp.diff(moment,a).subs(a,1)/2
            gap=sp.Poly((Q(1,3)-bound)*(second+lam)-2*cross**2,h,domain=sp.QQ)
            if gap.eval(sample)<=0 or (gap.degree()>0 and gap.count_roots(low,high)):
                raise ValueError('Unproved comparison')
            if any(gap.eval(end)<=0 for end in (low,high) if end not in (sp.oo,-sp.oo)):
                raise ValueError('Unproved interface')
    return True

if __name__=='__main__':
    for lam in (LEFT,RIGHT):
        loss=witness(lam)
        if loss>=V:raise ValueError('Witness fails to beat axis')
        compare(lam,loss)
        print(lam,'all equal magnitudes strictly excluded; axis margin',float(V-loss))
    try:compare(Q('0.02329825'),witness(Q('0.02329825')))
    except ValueError:print('Rejected false comparison below proposed crossing')
    else:raise RuntimeError('False comparison unexpectedly accepted')
