"""Exact algebra for the complex-projection proof. No numerical root tests."""
from check_equal_importance_restricted_crossing import ROOT,s,sp,chamber_moment
from progress_log import stage
import json,hashlib,platform
from pathlib import Path
q=1-s
a,b,h,T,w,c,u,r=sp.symbols('a b h T w c u r')
def check():
    with stage('recover-normalized-loss'):
        rows={}
        for code in ('++-+','++--'):
            M=chamber_moment(s,a,-1,b,code)
            A,B=[sp.cancel(z.subs(b,1-h)) for z in (M,M.diff(a))]
            E=sp.cancel(-A.diff(h)+T*B.diff(h))
            physical=chamber_moment(s,a*r,-r,(1-h)*r,code)
            assert sp.cancel(physical-r**2*A)==0
            assert sp.cancel(physical.diff(a)/r-r*B)==0
            assert sp.cancel(physical.diff(a)/r-2*r*B)!=0
            if code=='++-+':
                P=q*a**2/3+q*(1+s)*a/2+(2*s+1)/3-(q*a+1+s)*h+h**2-s*q*h**3/3-q**2*h**4/(12*a)
                Q=2*q*a/3+q*(1+s)/2-q*h+q**2*h**4/(12*a**2)
                R=q*(a-T)+1+s-2*h+s*q*h**2+q**2*(a+T)*h**3/(3*a**2)
                assert all(sp.cancel(x-y)==0 for x,y in zip((A,B,E),(P,Q,R)))
            else:
                assert sp.expand(A).coeff(h,3)==-q/3
                assert sp.cancel(B.coeff(h,2)-q**2/2)==0
                assert sp.cancel(E-(q*h**2+(q**2*T-a*q**2-2)*h+(a*a*q**2+3*a*q+3*s+3)/3-T*(q+2*a*q**2/3)))==0
                assert all(sp.Poly(z,a,h,T) for z in (A,B,E))
            rows[code]=[str(z) for z in (A,B,E)]
    with stage('exceptional-growth-balances'):
        As=-s*q*c**3/3-q**2*c**4/12;Bs=q**2*c**4/12
        assert sp.cancel(As.subs(c,-3*s/q)-(-s*q*c**3/12).subs(c,-3*s/q))==0
        big=-3*s/(q*(1+u))
        assert sp.cancel((As/Bs).subs(c,big)-(1+4*u)/3)==0
        Aw=-q*(-q*u)**3/3;Bw=q**2*(-q*u)**2/2
        assert sp.cancel(Aw/Bw-2*u/3)==0
        assert sp.solve((1+4*u)/3-2*u/3,u)==[-sp.S.Half]
        assert sp.cancel((Bs.subs(c,big)+w*Bw).subs(u,-sp.S.Half)-(108*s**4/q**2+w*q**4/8))==0
        assert sp.cancel((-s*q*c**3/3)/(q**2*c**4/12)*(-q*c/(3*s))-sp.Rational(4,3))==0
        assert sp.Rational(4,3)!=sp.Rational(1,2)
    return dict(status='exact identities verified; growth and projection arguments in proof',maps=rows,wrong_cross_factor_rejected=True,python=platform.python_version(),sympy=sp.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=ROOT/'certificates/finite-fiber-identities-v1.json'
    assert not path.exists()
    path.write_text(json.dumps(check(),indent=2)+'\n')
