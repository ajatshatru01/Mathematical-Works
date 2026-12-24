"""Equations for the asymmetric stationary family with two clipped outputs."""
from check_central_rays import P,Q,d,f,g,s,sp,parts
from functools import lru_cache

@lru_cache(maxsize=1)
def equations():
    first=next(x for x in parts(-1,1,f) if x[0]=="++-+")
    second=next(x for x in parts(-1,d*d,g) if x[0]=="++-+")
    _,A,B,D,N=first
    _,Aw,Bw,Dw,Nw=second
    A+=Aw;B+=Bw
    U=B*D-N*A
    ratio=P(d)*(N*A.diff(d)-2*D*B.diff(d))+2*U
    bias=N*Dw-Nw*D
    return [x.as_expr() for x in (bias,ratio,U,N,D,B)]

from flint import fmpq_mpoly_ctx, fmpq
ctx=fmpq_mpoly_ctx.get(("d","f","g","s"))
coords=(d,f,g,s)
domain=[(Q(9,25),Q(2,3)),(Q(0),Q(1)),(Q(0),Q(1)),(Q(1,4),Q(2,5))]

def convert(expr):
    return ctx.from_dict({m:fmpq(int(c.p),int(c.q)) for m,c in P(expr).terms()})

def to_poly(poly):
    return sp.Poly.from_dict({m:Q(int(c.p),int(c.q)) for m,c in poly.to_dict().items()},coords)

def reduced(z):
    # Remove positive powers of d and 1-S, preserving the sign and all physical zeros.
    delta,_,_,S=ctx.gens()
    for p in (delta,1-S):
        while True:
            quo,rem=divmod(z,p)
            if rem:break
            z=quo
    return z

def field():
    e,k,u,n,b,_=equations()
    e=convert(sp.cancel(e/(s-1)))
    k=convert(sp.cancel(k/(d*(s-1))))
    delta=ctx.gens()[0]
    a=[e.derivative(j) for j in range(3)]
    v=[k.derivative(j) for j in range(3)]
    vector=[a[(i+2)%3]*v[(i+1)%3]-a[(i+1)%3]*v[(i+2)%3] for i in range(3)]
    def diff(z):
        return sum(c*z.derivative(i) for i,c in enumerate(vector))
    u,n,b=map(convert,(u,n,b))
    pen=n*delta**2
    slope=reduced(diff(u)*pen-u*diff(pen))
    mag=reduced(diff(delta*n)*b-delta*n*diff(b))
    return e,k,vector,mag,slope,diff

def verify():
    from check_symmetric_threshold_band import cover
    e,k,field_vec,mag,slope,diff=field()
    constraints=list(map(to_poly,[e,-e,k,-k]))
    for name,poly in [('regular',field_vec[0]),('decreasing weak fraction',-field_vec[2]),('increasing interference',mag)]:
        print(name,cover([*constraints,to_poly(poly)],domain),flush=True)
    curvature=reduced(diff(slope))
    print("fold polynomials",slope.degrees(),curvature.degrees(),len(curvature),flush=True)
    print("minimum folds",cover([*constraints,to_poly(slope),to_poly(-slope),to_poly(curvature)],domain),flush=True)
def boundaries():
    from bernstein_separation import cover
    from check_dense_stationary_shape import E,N,D,q,certify
    a,b,*_=equations()
    rows=[P(sp.cancel(a/(s-1))),P(sp.cancel(b/(d*(s-1))))]
    for variable,value in [(f,0),(f,1),(g,0),(d,domain[0][0])]:
        l,r=[P(z.as_expr().subs(variable,value)) for z in rows]
        print("no boundary root",variable,value,cover([l,-l,r,-r],domain),flush=True)
    w=q*(D+N*(d-d*d))/2-d*N
    certify("affine before interface",[E,-E,w],[(Q(0),domain[0][0]),domain[1],domain[3]])
    box=[domain[0],domain[1],domain[3]]
    for label,tests in [("left",[-E.subs(f,0)]),("right",[E.subs(f,1)]),
                        ("unique f",[E,-E,E.diff(f)]),
                        ("interface orientation",[E,-E,w,-w,E.diff(d)*w.diff(f)-E.diff(f)*w.diff(d)])]:
        certify(label,tests,box)
    for x,sign in [(domain[0][0],1),(Q(11,20),-1)]:
        certify("interface bracket",[z.subs(d,x) for z in (E,-E,sign*w)],box)
if __name__=="__main__":
    boundaries()
    verify()
