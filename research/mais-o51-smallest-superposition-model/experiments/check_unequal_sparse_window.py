"""Uniform rational perturbation bound for the rescaled unequal threshold."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"solver"))
from sparse_threshold_chart import chart,coords,x,y,h,t,z,k,a,sp

def verify():
    target,n,d=chart()
    factors=sp.factor_list(d)
    print("denominator",factors,flush=True)
    # Bound each derivative on the actual chart, keeping the small z radius.
    variables=(x,y,h,t,k,z)
    rad=(5,3,1,sp.Rational(7,10),1,sp.Rational(1,1024))
    def norm(p):
        return sum(abs(v)*sp.prod(r**i for r,i in zip(rad,m))
                   for m,v in sp.Poly(p,*variables).terms())
    assert sp.expand(d-24*t**2*a**3)==0
    lower=24*sp.Rational(1,5)**2*sp.Rational(99,100)**3
    # Log denominator: 2 log t + 3 log a. Each |a_i|<=5/1024
    # and each |a_ij|<=1/1024 for the four shape directions.
    first,second=11,51
    N=norm(n)
    largest=N/lower
    for i in coords:
        for j in coords:
            bound=(norm(n.diff(i,j))+first*(norm(n.diff(i))+norm(n.diff(j)))+
                   (first**2+second)*N)/lower
            largest=max(largest,bound)
    print("uniform value and Hessian error per unit z <",sp.ceiling(largest),flush=True)
    assert largest<60000
    assert 4*sp.Rational(2)**(-30)*largest<sp.Rational(1,12)
    return sp.cancel(n/d)
if __name__=="__main__":
    verify()
