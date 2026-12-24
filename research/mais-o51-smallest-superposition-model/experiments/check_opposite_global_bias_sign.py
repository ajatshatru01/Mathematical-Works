"""Symbolic derivative identities ruling out nonpositive opposite-sign global biases."""
from check_intermediate_disappearance import Q,sp,s,a,b,q,chamber_moment

def verify():
    x,y=sp.symbols("x y",positive=True)
    first=(q**2*(1-y)**4*(4*s*x+q*(1-y))*
           (6*s*x*y+q*(1-y)*(1+2*y))/(36*x*x))
    z=x/(1-y)
    second=(q**2*(q*x*(3-2*x)+6*y*(1-y-q*x))*
            (1-y)**3*(4-q*(z**3-4*z*z+6*z))/36)
    for code,expected in [("-+--",first),("-+-+",second)]:
        moment=chamber_moment(s,a,-x,b,code)
        cross=moment.diff(a)/2
        D=moment.diff(b)
        N=2*cross.diff(b)
        radial=N*(2*moment.diff(a)+x*moment.diff(x))-2*D*(2*cross.diff(a)+x*cross.diff(x))
        assert sp.cancel(radial.subs({a:1,b:-y})-expected)==0
        print(code,"factored identity verified")
if __name__=="__main__":
    verify()
