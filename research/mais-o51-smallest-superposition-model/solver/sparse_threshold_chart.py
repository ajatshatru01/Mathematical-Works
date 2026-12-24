"""Exact rescaling of the mixed-chamber threshold quotient."""
import sympy as sp
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algebraic"))
from unified_loss import chamber_moment

z,x,y,h,t,k=sp.symbols("z x y h t k")
coords=(x,y,h,t)
alpha,b=sp.symbols("alpha b")
q=z**2
a=1+t*z*x
def loss(code,signal,bias):
    m=chamber_moment(1-q,alpha,-t,b,code)
    return (q/3+m-m.diff(alpha)).subs({alpha:signal,b:bias})
@lru_cache(maxsize=1)
def chart():
    F=loss("++-+",a,t*q*y)+k*q*loss("++--",t**2/a,t*z*h)
    target=k*(2-t*t)/6-(1-t/2)/6-x*x/6-y*y/2-k*h*h/2
    residual=sp.cancel(((k*q*(q/3-q*q/4)-F)/(2*t*t*q*q)-target)/z)
    n,d=sp.fraction(residual)
    return target,n,d
