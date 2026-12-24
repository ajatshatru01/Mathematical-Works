"""Desingularize the common-chamber curvature condition as sparsity tends to one."""
from check_sparse_common_saddle import tests,Q,sp
from intermediate_clipped_family import ctx,to_poly
from flint import fmpq
from bernstein_separation import cover
u,y,z,x=ctx.gens()
zero=0*x
def scaled(poly):
    raw=ctx.from_dict({m:fmpq(int(c.p),int(c.q)) for m,c in poly.terms()})
    out=raw.compose(1+x*x*u,x*y,x*z,1-x)
    while not divmod(out,x)[1]:out=out//x
    return out

def reduce_at_corner(t,e,k):
    e0=e.compose(u,y,z,zero);k0=k.compose(u,y,z,zero)
    half=(zero+1)/2
    for i in range(8):
        face=t.compose(u,y,z,zero)
        mid=face.compose(u,half,z,zero)
        val=mid.compose(u,half,-half,zero)
        if val:
            return t,val
        a,ra=divmod(face-mid,e0)
        b,rb=divmod(mid,k0)
        assert not ra and not rb
        t,rem=divmod(t-a*e-b*k,x)
        assert not rem
    raise ValueError("corner reduction did not terminate")

def verify():
    rows=tests()
    e,k=scaled(rows[0]),scaled(rows[2])
    for source in [rows[-2],rows[-3]]:
        row,val=reduce_at_corner(scaled(source),e,k)
        print("corner curvature",val,flush=True)
        if val.is_constant() and val.to_dict().get((0,0,0,0),0)>0:
            active=[e,-e,k,-k,scaled(rows[-1]),row]
            print("sparse common chamber",cover(list(map(to_poly,active)),[(Q(0),Q(130)),(Q(0),Q(5)),(-Q(2),Q(2)),(Q(0),Q(".1"))]),flush=True)
            return
    raise ValueError("no positive curvature obstruction")
def small_ratio():
    from check_central_rays import s,q,v,A0,B0,h,Q
    from integer_bernstein_cover import positive_cover
    high=(Q(".9"),Q(1))
    tmax=q/s**2
    length=1-2*q
    weak=q*length**3/3-q*q*length**4/(4*(s+q*length))
    margin=v-weak/2
    trial=2*q/3-2*B0.subs(h,q/2)+A0.subs(h,q/2)/2
    gaps=[margin/q,(v-2*margin*tmax**2-trial)/q,
          (v-trial-margin/2)/q]
    for gap in gaps:
        n,b=sp.fraction(sp.cancel(gap))
        print("small ratio margin",positive_cover([sp.Poly(n*b,s)],[high]),flush=True)
if __name__=="__main__":
    small_ratio()
    verify()
