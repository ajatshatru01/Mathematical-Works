"""Certified supporting bounds for the continuum half-slice subdivision."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
import half_endpoint_kernel as k
import certified_global as legacy
from flint import arb

def bracket(a,t,sign,hint):
    # The lower-bias barrier ensures any competitive positive minimum is on
    # this upper branch. Negative sign has unconditional bias uniqueness.
    if (1-a)/4-t>0:
        return (1-a-sign*t)/4
    width=max(1e-13,float(a.rad()+t.rad())*1.4)
    for _ in range(8):
        lo=hint-width;hi=hint+width
        if lo > -a and k.bias_derivative(a,sign*t,lo,sign)<0 and k.bias_derivative(a,sign*t,hi,sign)>0:
            b=lo.union(hi)
            # Interval Newton only after a valid initial bracket.
            bs=k.codes(a,sign*t,b,sign)
            curvature=k.hull([k.hv(a,sign*t,b,c)[2][2] for c in bs])
            if curvature>0:
                n=hint-k.bias_derivative(a,sign*t,hint,sign)/curvature
                if b.overlaps(n):b=b.intersection(n)
            return b
        width*=1.8
    return None

def negative(S,a,t,hint,mu,q):
    return bracket(a,t,-1,hint)

def positive(S,a,t,mu,q,v):
    _,h=legacy._G_lower_point(S,q,mu,v,arb(a.mid()),arb(t.mid()),1)
    b=bracket(a,t,1,h)
    return [b] if b is not None else [(-a.upper()).union(mu)]

def point_bound(S,q,mu,v,a,z,sign):
    _,h=legacy._G_lower_point(S,q,mu,v,a,z,sign)
    t=sign*z
    b=bracket(a,t,sign,h)
    if b is not None:
        val=k.hull([k.fv(a,z,b,c) for c in k.codes(a,z,b,sign)])
        return arb(max(arb(0),min(v.lower(),val.lower()))),h
    # Only biases in [-a,mu] can minimize below v for positive interference.
    # Bound the minimum there using the point value, slope and curvature.
    low=-a.upper() if sign>0 else -a.upper()
    high=mu if sign>0 else mu+t
    best=v.lower()
    todo=[(low.union(high),0)]
    while todo:
        box,depth=todo.pop()
        mid=arb(box.mid())
        f,g,H=k.block(a,z,box,a,z,mid,sign)
        dx=box-mid
        lower=f+g[2]*dx+H[2][2]*dx*dx/2
        if lower>best:continue
        if depth==8:
            best=min(best,lower.lower());continue
        todo.extend([(box.lower().union(mid),depth+1),(mid.union(box.upper()),depth+1)])
    return arb(max(arb(0),best)),h
