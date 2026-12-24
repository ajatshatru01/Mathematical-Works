"""Checks for the two-sign axis comparison and the dense coexistence theorem."""
import sympy as sp

s,h,x=sp.symbols("s h x")
q=1-s
mu=q/2
v=q/3-mu**2
D=q*(v+(h-mu)**2/4)+s*(s*h**2+q*h**3/3)-v
cubic=2*v*3*(q-2*h)/4-q**2*(1-h)**4/6
P=144*s**6-360*s**5+129*s**4-12*s**3-26*s**2-4*s+1


def verify():
    difference=q*((x+s)**3-x**3)/3-s*x**2
    if sp.expand(difference-s**2*(x*(q-x)+q*s/3))!=0:
        raise ValueError("Reflected atom comparison")
    if sp.factor(D.subs(h,mu)+s*q*(1-mu)**3/3)!=0:
        raise ValueError("Local threshold positivity")
    expected=(s-1)**4*(s+1)**2*(3*s+1)**2*P/9216
    if sp.factor(sp.resultant(sp.diff(D,h),cubic,h)-expected)!=0:
        raise ValueError("Cubic elimination")
    if sp.Poly(P,s).count_roots(0,1)!=1 or cubic.subs({s:0,h:sp.S.Half})!=-sp.Rational(1,96):
        raise ValueError("Cubic sign boundary")
    print("Reflected atom identity, positive local threshold, unique possible cubic zero, dense sign verified")


if __name__=="__main__":
    verify()
