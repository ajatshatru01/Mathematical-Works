"""Locate and order the activation-interface transitions on the low asymmetric rays."""
from check_dense_stationary_shape import E,U,N,D,A,B,d,f,s,Q,sp,q,v
from check_central_rays import A0,B0,h,unit
from bernstein_separation import cover
from functools import lru_cache
V=sp.cancel((U-q*d*E/72)/d**2)
W=q*(D+N*(d-d*d))/2-d*N
box=[(Q(9,25),Q(11,20)),unit,(Q(1,4),Q(2,5))]
axes=(d,f,s)
poly=lambda e:sp.Poly(e,*axes)
def proof(extra,band):
    eq=list(map(poly,(E,-E,W,-W)))
    return cover(eq+extra,box[:2]+[band])
@lru_cache(maxsize=1)
def interface_field():
    e,w=map(poly,(E,W))
    # The d,f determinant has sign positive since W falls along E=0 and E_f>0.
    jac=e.diff(d)*w.diff(f)-e.diff(f)*w.diff(d)
    xs=e.diff(f)*w.diff(s)-e.diff(s)*w.diff(f)
    ys=e.diff(s)*w.diff(d)-e.diff(d)*w.diff(s)
    return jac,lambda z: xs*z.diff(d)+ys*z.diff(f)+jac*z.diff(s)
def activation():
    jac,tangent=interface_field()
    x,n=map(poly,(V,N))
    slope=n*tangent(x)-x*tangent(n)
    print("activation penalty increases",proof([slope],box[2]),flush=True)
    for point,sign in [(Q(".26639"),-1),(Q(".26641"),1)]:
        tests=[poly(z.subs(s,point)) for z in (E,-E,W,-W,sign*V)]
        print("activation endpoint",point,cover(tests,box),flush=True)

def seam_gap():
    # Positive gap means the symmetric trial beats the asymmetric interface.
    # On E=W=0, J_as=q/3+v-r B, L=V/(2N).
    return ( (v-q/3)*D-N*B )*(2*N*A0+V)+4*N*D*B0**2

def comparisons():
    axes4=(d,f,s,h)
    t=lambda x:sp.Poly(x,*axes4)
    eq=[t(z) for z in (E,-E,W,-W)]
    gap=t(seam_gap())
    # For the lower band compare with *every* symmetric shape; for the upper
    # band one optimized-scale feasible witness suffices on each shape.
    low=(Q(".26639"),Q(".3441"))
    print("asymmetric wins at interface",cover([*eq,-t(V),-gap],box[:2]+[low,unit]),flush=True)
    high=(Q(".34414"),Q(2,5))
    trials=[poly(gap.as_expr().subs(h,Q(k,10000))) for k in (5055,4900,4600,4300,4000,3700)]
    print("symmetric wins at interface",proof(trials,high),flush=True)
def transverse():
    axes4=(d,f,s,h)
    t=lambda x:sp.Poly(x,*axes4)
    jac,der=interface_field()
    left,right=Q(".3441"),Q(".34414")
    box4=box[:2]+[(left,right),unit]
    gap=t(seam_gap())
    stat=t(B0.diff(h)*(2*N*A0+V)-N*B0*A0.diff(h))
    eq=[t(E),-t(E),t(W),-t(W),stat,-stat,gap,-gap]
    inner=[(Q(".435"),Q(".439")),(Q(".318"),Q(".322")),(left,right),(Q(".503"),Q(".508"))]
    for j in [0,1,3]:
        for side in [(box4[j][0],inner[j][0]),(inner[j][1],box4[j][1])]:
            region=box4.copy();region[j]=side
            print("localize exchange",j,side,cover(eq,region),flush=True)
        box4[j]=inner[j]
    # Differentiate at fixed h. At an optimized tie the h derivative is zero.
    x,y=der(poly(d)),der(poly(f))
    total=t(x.as_expr())*gap.diff(d)+t(y.as_expr())*gap.diff(f)+t(jac.as_expr())*gap.diff(s)
    print("oriented exchange",cover([total],inner),flush=True)
if __name__=="__main__":
    activation()
    comparisons()
    transverse()
