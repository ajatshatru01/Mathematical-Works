"""Ordinary finite parameter rectangle forcing threshold coexistence."""
import sympy as sp
from integer_bernstein_cover import positive_cover
from check_intermediate_disappearance import chamber_moment

s,a=sp.symbols("s a")
q=1-s
v=q/3-q*q/4
r=sp.Rational(639,1000)
b=sp.Rational(3281,25000)
m=chamber_moment(s,a,-r,b,"++-+")
F=sp.cancel((q/3+m-m.diff(a)).subs(a,r))
lower=q*v+q*s**2*(q/2)**2/(q+4*s**2)

def verify():
    band=[(sp.Rational(59,100),sp.Rational(2,3))]
    for importance in (sp.Rational(4,5),sp.Integer(1)):
        W=(importance*v-(1+importance)*F)/(2*r**2)
        for gap in (W,W-(importance*v-lower)/2):
            n,d=sp.fraction(sp.cancel(gap))
            print("positive margin",importance,positive_cover([sp.Poly(n*d,s)],band))
if __name__=="__main__":
    verify()
