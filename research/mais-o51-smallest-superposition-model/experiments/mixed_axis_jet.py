"""Physical straight-signal derivative in a,c with t=sqrt(ac)."""
from common_corner_profile import *
from functools import lru_cache
from time import monotonic
x,u,y,z,l=sp.symbols('x u y z l')
def derivative(f,j):
    if j==0:return (f.diff(a)+t*f.diff(t)/(2*a)).expand()
    if j==1:return (f.diff(t)*a/(2*t)).expand()
    return f.diff(b)
def expr(weak,large,original=True):
    signal=t*t/a if weak else a
    if original:
        f=sp.cancel(chamber_loss(1-q,signal,-t,b,'++--' if weak else '++-+')/q).expand()
    else:
        D=((signal+b)**4-b**4)/(12*signal*t)
        if not weak:D-=(signal+b-t)**4/(12*signal*t)
        g=D.diff(a)*(-a*a/t**2 if weak else 1)
        f=sp.cancel((1-q)*((1-signal)**2/3+(signal-1)*b+b*b/q+b**3/(3*t))+q*(sp.Rational(1,3)+D-g)).expand()
    @lru_cache(None)
    def jet(js):
        if not js:return f
        return derivative(jet(js[:-1]),js[-1])
    def J(*j):return jet(tuple(j))
    # Replace occurrences of a-1 ONLY in negative t powers after clearing poles.
    def scale(v):
        v=sp.cancel(v.subs({b:q*k if weak else q*t*t*h,q:r*t}))
        v=sp.cancel(v.subs(t,r*l) if large else v.subs(r,t*l))
        den=sp.denom(v);num=sp.numer(v)
        for axis in ([r,l] if large else [t,l]):
            while den.subs(axis,0)==0:
                n0=num.subs(axis,0)
                if n0.subs(a,1)!=0:raise ValueError((weak,large,axis,n0))
                sub=sp.cancel(n0/(a-1))*(r*l if large else t)**2*x
                num=sp.cancel((num-n0+sub)/axis);den=sp.cancel(den/axis)
        return sp.cancel(num/den)
    # B is weak velocity divided by r on large chart, by q on small.
    m=r if weak and large else q
    obj={'aa':J(0,0),'ac':J(0,1)-J(1)/a,'ab':m*J(0,2),'ba':J(0,2)*q/m,'bc':J(1,2)*q/m,'bb':J(2,2)*q,
         'bias':J(2),'ratio':(J(0)-J(1)*t*t/a**2)/t**2}
    obj['cc']=J(1,1)*((t/r)**2 if large else 1)
    G=f
    for i in range(1,5):
        G=(u*derivative(G,0)+derivative(G,1)+B*m*derivative(G,2)).expand()
        if i>=3:obj[str(i)]=G*t**(2*i-3)/q*((t/r)**2 if large else 1)
    return {key:scale(v) for key,v in obj.items()}
def make():
    for large in (False,True):
        for weak in (False,True):
            with stage('derive',large=large,weak=weak):
                result=expr(weak,large)
                for key,f in result.items():
                    f0=sp.factor(f.subs(r if large else t,0))
                    print(large,weak,key,len(str(f)),f0,flush=True)
if __name__=='__main__':make()
