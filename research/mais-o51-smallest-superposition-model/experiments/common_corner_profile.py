"""Uniform profile cubic via the physical Hessian in the sparse common corner."""
from audit_interior_radial import chamber_loss,sp,stage,emit,ROOT
from flint import arb,ctx
from pathlib import Path
from math import comb
import hashlib,platform,sys,json,flint
ctx.prec=192
a,t,b,q,r,h,k,A,B,w=sp.symbols('a t b q r h k A B w')
def build(weak):
    f=sp.cancel(chamber_loss(1-q,t*t/a if weak else a,-t,b,'++-+')/q).expand()
    def red(z):return sp.cancel(z.subs({q:r*t,b:t-t*t*k if weak else t*t*h}))
    H=[red(f.diff(a,2)),red(f.diff(a,b)),red(t*f.diff(b,2)),red(f.diff(a,t)/t),red(f.diff(t,b)/(1 if weak else t))]
    direction=[t*A,1,t*B if weak else t*t*B]
    # Freeze direction before taking derivatives.
    u,v=sp.symbols('u v')
    g=f
    for i in range(3):g=(u*g.diff(a)+g.diff(t)+v*g.diff(b)).expand()
    H.append(red(g.subs({u:direction[0],v:direction[2]})*(t if weak else 1/t)))
    if weak:
        # Remove a nonpositive pole, leaving a polynomial upper bound.
        H[-1]=sp.cancel(H[-1]+2*a*a*k*r/t)
    emit('scalar-jets',weak=weak,den=[str(sp.denom(z)) for z in H])
    return [sp.cancel(z) for z in H]
def poly(f):
    n,d=map(lambda x:sp.Poly(x,t,a,r,h,k,A,B,domain=sp.ZZ),sp.fraction(f))
    assert len(d.terms())==1 and not d.terms()[0][0][0],(d,n.as_expr().subs(t,0))
    return n.terms(),d.terms()[0]
def val(p,X):
    terms,(e,c)=p
    def mon(e,c):
        y=arb(int(c))
        for x,j in zip(X,e):
            if j:y*=x**j
        return y
    return sum(mon(i,v) for i,v in terms)/mon(e,c)
def bounds(lo,hi):return arb(lo).union(arb(hi))
def evaluate(pair,X):
    S,W=pair
    t0,a0,r0,h0,k0,weight=X
    base=X[:5]
    (aa,ab,bb,at,bt),(cc,cd,dd,ct,dt)=[[val(p,base) for p in row[:5]] for row in pair]
    pivot=aa-t0*ab*ab/bb+weight*(cc-t0*cd*cd/dd)
    if not (bb>0 and dd>0 and pivot>0):return None
    vel=-(at-t0*ab*bt/bb+weight*(ct-cd*dt/dd))/pivot
    vs=-(bt+ab*vel)/bb;vw=-(dt+t0*cd*vel)/dd
    x=val(S[-1],base+[vel,vs]);y=val(W[-1],base+[vel,vw])
    upper=y.upper()-2*a0.lower()**2*r0.lower()*max(arb(0),k0.lower())/t0.upper()
    return [pivot,vel,vs,vw,x,upper,t0*x+(r0*a0/16)*upper]
def run():
    with stage('exact-transverse-jets'):
        pair=[[poly(z) for z in build(weak)] for weak in (False,True)]
        emit('tables',sizes=[[len(p[0]) for p in row] for row in pair])
    X=[bounds(0,'1/31'),bounds('19/20','32/31'),bounds('9/5','13/6'),bounds(0,'2'),bounds(0,'20/19'),bounds(0,'101/100')]
    with stage('corner-evaluation'):
        import itertools
        counts=[2,2,2,2,16,2];miss=[];n=0
        for idx in itertools.product(*map(range,counts)):
            box0=[x.lower()+(x.upper()-x.lower())*(arb(i)+bounds(0,1))/m for i,m,x in zip(idx,counts,X)]
            v=evaluate(pair,box0);n+=1
            if v is None or not(v[-1]<0 and v[-2]<0):miss.append((idx,list(map(str,v or []))))
            if n%128==0:emit('panel',completed=n,miss=len(miss))
        print(len(miss),miss[:2])
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
