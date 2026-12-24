"""Normalized stationarity and interference-order tests on positive-q strips."""
from functools import lru_cache
from flint import fmpq, fmpq_mpoly_ctx
from check_sparse_stationary_orbit import system,Q,sp,d,f,g,s
from check_central_rays import h,A0,B0
from bernstein_separation import cover

# Coordinates (d,y,z,q,H): f=q*d*y, d*(1-d)*g=q*z, h=q*H.
ctx=fmpq_mpoly_ctx.get(("d","y","z","q","H"))
X,Y,Z,q,H=ctx.gens()
syms=(d,f,g,s,h)

def cast(p):
    return sp.Poly.from_dict({k:Q(int(v.p),int(v.q)) for k,v in p.to_dict().items()},syms)

def normalized(expr):
    original=sp.Poly(expr,*syms)
    G=original.degree(g)
    grouped={}
    for (i,j,k,l,m),v in original.terms():
        terms=grouped.setdefault((k,l),{})
        key=(i+j+G-k,j,k,j+k+m,m)
        terms[key]=fmpq(int(v.p),int(v.q))
    out=sum(ctx.from_dict(terms)*(1-X)**(G-k)*(1-q)**l
            for (k,l),terms in grouped.items())
    for factor in (X,1-X,q,1-q):
        while out:
            quotient,rem=divmod(out,factor)
            if rem:break
            out=quotient
    return out

@lru_cache(maxsize=1)
def equations():
    e,k,u,n,b,B=[p.as_expr() for p in system()]
    at=A0.diff(h);bt=2*B0.diff(h)
    scale=2*n*d*d*(B0*at-bt*A0)-bt*u
    value=n*B*at-2*b*bt*B0
    order=bt*b-d*n*at
    return [normalized(v) for v in (e,k,scale,value,order)]

def verify():
    a,b,sc,val,order=map(cast,equations())
    base=[a,-a,b,-b]
    box=[(Q(".4"),Q(".975")),(Q(0),Q(3)),(Q(0),Q("2.5")),(Q(".1"),Q(".2")),(Q(0),Q(10))]
    for j,sub in [(1,(Q(".38"),Q(".64"))),(2,(Q(".38"),Q(".62"))),(4,(Q(".30"),Q(".70")))]:
        for side in [(box[j][0],sub[0]),(sub[1],box[j][1])]:
            dom=box.copy();dom[j]=side
            eq=base if j<4 else base+[sc,-sc]
            # Fraction g<=1 and the previously localized f<=0.11.
            tests=eq+[cast(q*Z-X*(1-X)),cast(q*X*Y-fmpq(11,100))]
            print("localization",j,side,cover(tests,dom),flush=True)
        box[j]=sub
    tests=base+[sc,-sc,val,-val,order,cast(q*Z-X*(1-X))]
    print("tie orientation",cover(tests,box),flush=True)
if __name__=="__main__":
    verify()
