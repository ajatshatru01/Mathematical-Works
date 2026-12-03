"""Remove the equal-weight symmetry degeneracy in the common clipped chamber."""
import sympy as sp
from functools import lru_cache
from check_intermediate_disappearance import s,q,v,Q,a,b,chamber_moment
from bernstein_separation import cover
C,m,p,z=sp.symbols("C m p z")
axes=(C,m,p,s)
poly=lambda e:sp.Poly(e,*axes)
@lru_cache(maxsize=1)
def moments():
    M=chamber_moment(s,a,-1,b,"++-+")
    def symmetric_sum(expr):
        # a=C+z, 1/a=C-z and z^2=C^2-1. Sum the two conjugate terms.
        out=0
        for (power,bpow),co in sp.Poly(sp.expand(expr*a**2),a,b).terms():
            apow=power-2
            term=sp.Poly((C+(1 if apow>=0 else -1)*z)**abs(apow)*(m+p*z)**bpow,z)
            out+=2*co*sum(val*(C*C-1)**(j//2) for (j,),val in term.terms() if j%2==0)
        return poly(out)
    return symmetric_sum(M),symmetric_sum(M.diff(a)/2)

def tests():
    A,B=moments()
    N=2*B.diff(m); D=A.diff(m)
    zero1=N*A.diff(C)-2*D*B.diff(C)
    zero2=(N*A.diff(p)-2*D*B.diff(p)).exquo(poly(C*C-1))
    def H(i,j):
        return B*(N*A.diff(i).diff(j)-2*D*B.diff(i).diff(j))-2*D*B.diff(i)*B.diff(j)
    det=H(C,C)*H(m,m)-H(C,m)**2
    infeasible=poly((1+p)**2*(C**2-1)-(m+C-1)**2)
    return [zero1,-zero1,zero2,-zero2,poly(2*q/3-v)*D-N*B,N*A-D*B,-det,-H(C,C),infeasible]

def verify(band):
    rows=tests()
    print("symmetry-reduced saddle",cover(rows,[(Q(1),Q(5,4)),(Q(0),Q(1)),(-Q(2,5),Q(2,5)),band]),flush=True)
if __name__=="__main__":
    from check_intermediate_exchange import clipped_tests,unit
    band=(Q(".76338"),Q(".8"))
    print("small ratio",cover(clipped_tests(),[(Q(0),Q(1,2)),unit,unit,band]),flush=True)
    verify(band)
