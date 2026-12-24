"""Upper-ray continuation using fold orientation and local comparisons at ties."""
from check_sparse_stationary_orbit import Q,sp,d,f,g,s,unit,P,system,cover
from intermediate_clipped_family import convert,to_poly,reduced,ctx
from check_central_rays import h,A0,B0
from functools import lru_cache
band=(Q(".8"),Q(".9"))
ratio=(Q(".4"),Q(".975"))
region=[ratio,unit,unit,band]
near=[ratio,(Q(".012"),Q(".11")),(Q(".1"),Q(1)),band]
@lru_cache(maxsize=1)
def derivative_data():
    e,k,u,n,b,_=system()
    E,K,U,N,D=map(lambda z:convert(z.as_expr()),(e,k,u,n,b))
    a=[E.derivative(j) for j in range(3)]
    v=[K.derivative(j) for j in range(3)]
    x=[a[(i+2)%3]*v[(i+1)%3]-a[(i+1)%3]*v[(i+2)%3] for i in range(3)]
    def deriv(z):
        return sum(c*z.derivative(i) for i,c in enumerate(x))
    delta=ctx.gens()[0]
    den=N*delta**2
    slope=reduced(deriv(U)*den-U*deriv(den))
    mag=reduced(deriv(delta*N)*D-delta*N*deriv(D))
    return x,deriv,slope,mag

def shape():
    e,k,u,*_=system();eq=[e,-e,k,-k]
    for i,side in [(1,(Q(0),near[1][0])),(1,(near[1][1],Q(1))),(2,(Q(0),near[2][0]))]:
        reg=region.copy();reg[i]=side
        print("range",cover(eq,reg),flush=True)
    x,deriv,slope,mag=derivative_data()
    for label,test in [("regular",x[0]),("interference",mag)]:
        print(label,cover(eq+[to_poly(test)],near),flush=True)
    print("outgoing boundary",cover([P(z.as_expr().subs(g,1)) for z in eq+[to_poly(x[2])]],near),flush=True)
    print("zero penalty",cover(eq+[u],near),flush=True)
    z=to_poly(slope)
    lower=near.copy();lower[0]=(ratio[0],Q(".8"))
    print("decreasing",cover(eq+[-z],lower),flush=True)
    upper=near.copy();upper[0]=(Q(".8"),ratio[1]);upper[2]=(near[2][0],Q(".8"))
    print("decreasing before fold",cover(eq+[-z],upper),flush=True)
    upper[2]=(Q(".8"),Q(1))
    from bounded_taylor_cover import disjunction
    a,b=[convert(row.as_expr()) for row in (e,k)]
    bend=reduced(deriv(slope))
    print("minimum folds",disjunction([a,-a,b,-b,slope,-slope,bend],upper),flush=True)

def prerequisites():
    from check_sparse_stationary_orbit import limits,anchor
    from check_sparse_common_saddle import verify
    from check_intermediate_exchange import clipped_tests
    print("small common ratio",cover(clipped_tests(),[(Q(0),Q(".5")),unit,unit,band]),flush=True)
    verify(band)
    limits(ratio,band)
    anchor(ratio,band,(Q(".018"),Q(".046")),(Q(".18"),Q(".46")))

if __name__=="__main__":
    prerequisites()
    shape()
    from check_sparse_normalized_ties import verify
    from check_sparse_false_sign import verify as false_control
    verify()
    false_control()
