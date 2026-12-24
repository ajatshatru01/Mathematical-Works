"""Stationary sparse asymmetric orbit on the first upper sparsity interval."""
from check_central_rays import P,Q,d,f,g,s,q,v,sp,parts,unit
from bernstein_separation import cover
from functools import lru_cache
band=(Q(".76338"),Q(".8"))
ratio=(Q(3,5),Q(".93"))
@lru_cache(maxsize=1)
def system():
    _,A,B,D,N=next(x for x in parts(-1,1,f) if x[0]=="++-+")
    _,Aw,Bw,Dw,Nw=next(x for x in parts(-1,d*d,g) if x[0]=="++--")
    A+=Aw; B+=Bw
    U=B*D-N*A
    E=N*Dw-D*Nw
    K=P(d)*(N*A.diff(d)-2*D*B.diff(d))+2*U
    def strip(z):
        for fac in (q,d,1-d):
            while z.rem(P(fac)).is_zero:z=z.exquo(P(fac))
        return z
    return strip(E),strip(K),U,N,D,B

def limits(ratio=ratio,band=band):
    e,k,u,n,den,b=system(); zs=[e,-e,k,-k]
    val=P(2*q/3-v)*den-n*b
    print("outside candidate",cover(zs+[val,-u],[(Q(0),ratio[0]),unit,unit,band]),flush=True)
    from check_central_rays import checks
    strong=next(x for x in parts(-1,1,f) if x[0]=="++-+")
    weak=next(x for x in parts(-1,d*d,g) if x[0]=="++--")
    print("large ratio",cover(zs+checks(-1,strong,weak)[1:],[(ratio[1],Q(1)),unit,unit,band]),flush=True)
    for x,z in [(f,Q(0)),(f,Q(1)),(g,Q(0))]:
        a,b=[P(row.as_expr().subs(x,z)) for row in (e,k)]
        print("absent face",x,z,cover([a,-a,b,-b],[ratio,unit,unit,band]),flush=True)
def field_signs():
    from intermediate_clipped_family import convert,to_poly,reduced,ctx
    from check_symmetric_threshold_band import cover as simple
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
    for label,poly in [("regular",x[0]),("weak face orientation",x[2])]:
        tests=[e,-e,k,-k,to_poly(poly)]
        if label=="weak face orientation":
            tests=[P(z.as_expr().subs(g,1)) for z in tests]
        print(label,simple(tests,[ratio,unit,unit,band]),flush=True)

    for i,side in [(1,(Q(0),Q(".04"))),(1,(Q(".14"),Q(1))),(2,(Q(0),Q(".25")))]:
        dom=[ratio,unit,unit,band];dom[i]=side
        print("derivative localization",cover([e,-e,k,-k],dom),flush=True)
    moving=to_poly(-slope)
    for lo,hi,cap in windows():
        print("decreasing lambda on winning range",lo,hi,cover([e,-e,k,-k,moving],[(ratio[0],cap),(Q(".04"),Q(".14")),(Q(".25"),Q(1)),(lo,hi)]),flush=True)

def windows():
    return [tuple(map(Q,row)) for row in [(".76338",".775",".86"),(".775",".7875",".869"),(".7875",".8",".8795")]]

def cap_exclusion():
    from check_central_rays import A0,B0,h
    e,k,u,n,b,B=system()
    for lo,hi,cap in windows():
        ht=Q(".11553")-Q(".538")*(s-band[0])
        at=P(A0.subs(h,ht));bt=P(B0.subs(h,ht))
        tests=[e,-e,k,-k,P(2*q/3-v)*b-n*B,4*b*P(d*d)*bt**2-B*(2*n*P(d*d)*at+u)]
        cut=Q(".579")-Q(".33")*(s-band[0])
        tests.append(P(d)*n-P(cut)*b)
        print("upper ratio cutoff",cap,cover(tests,[(cap,ratio[1]),unit,unit,(lo,hi)]),flush=True)

def separation():
    from check_central_rays import A0,B0,h
    e,k,u,n,b,B=system(); eq=[e,-e,k,-k]
    cut=Q(".579")-Q(".33")*(s-band[0])
    sym=A0.diff(h)*(2*q/3-v)-4*B0.diff(h)*B0
    tgap=2*B0.diff(h)-cut*A0.diff(h)
    print("symmetric interference cutoff",cover([sp.Poly(z,h,s) for z in (sym,-sym,tgap)],[unit,band]),flush=True)
    tests=eq+[P(cut)*b-P(d)*n,P(2*q/3-v)*b-n*B,-u]
    for H in [Q(".11553")-Q(".538")*(s-band[0]),Q(".10"),Q(".08"),Q(".05")]:
        at=P(A0.subs(h,H));bt=P(B0.subs(h,H))
        tests.append(4*b*P(d*d)*bt**2-B*(2*n*P(d*d)*at+u))
    print("asymmetric interference cutoff",cover(tests,[ratio,unit,unit,band]),flush=True)
    print("zero penalty",cover(eq+[u],[ratio,unit,unit,band]),flush=True)
def anchor(ratio=ratio,band=band,fbox=(Q(".048"),Q(".081")),gbox=(Q(".35"),Q(".54"))):
    e,k,*_=system()
    x=ratio[0]; e,k=[P(z.as_expr().subs(d,x)) for z in (e,k)]
    eq=[e,-e,k,-k]
    region=[ratio,unit,unit,band]
    near=[ratio,fbox,gbox,band]
    for j in (1,2):
        for side in [(Q(0),near[j][0]),(near[j][1],Q(1))]:
            part=region.copy();part[j]=side
            print("anchor localization",j,side,cover(eq,part),flush=True)
        region[j]=near[j]
    jac=sp.Matrix([[z.diff(i).as_expr() for i in (f,g)] for z in (e,k)])
    mid={f:sum(near[1])/2,g:sum(near[2])/2,s:sum(band)/2}
    mat=jac.subs(mid).inv()*jac
    for i,j in [(0,0),(1,1)]:
        print("anchor diagonal",cover([P(mat[i,j])],near),flush=True)
    print("anchor determinant",cover([P(sp.cancel(mat.det(method="domain-ge")))],near),flush=True)
if __name__=="__main__":
    limits()
    anchor()
    separation()
    cap_exclusion()
    field_signs()


