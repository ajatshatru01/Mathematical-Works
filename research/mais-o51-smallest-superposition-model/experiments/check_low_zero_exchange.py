"""Certify the change of the low-sparsity winning orbit at zero penalty."""
from check_central_rays import sp,Q,d,f,g,s,h,P,q,v,A0,B0,parts,unit
from bernstein_separation import cover
from check_dense_stationary_shape import E,N,D,U,certify
from intermediate_clipped_family import equations,domain

def data():
    strong=next(x for x in parts(-1,1,f) if x[0]=="++-+")
    weak=next(x for x in parts(-1,d*d,g) if x[0]=="++-+")
    return (strong[1]+weak[1],strong[2]+weak[2],strong[3],strong[4])

def lower():
    A,B,_,_=data()
    sub={d:Q(".56357"),f:Q(".41852"),g:Q(".822")}
    aw=A.as_expr().subs(sub);bw=B.as_expr().subs(sub)
    gap=sp.Poly(bw**2*A0-2*B0**2*aw,h,s)
    print("asymmetric zero-penalty trial",cover([gap],[unit,(Q(1,4),Q(".29359"))]),flush=True)

def upper():
    box=(Q(".29361"),Q(2,5))
    weak=d*N-q*(D+N*(d-d*d))/2
    V=sp.cancel((U-q*d*E/72)/d**2)
    certify("no affine zero-penalty competitor",[E,-E,V,-V,weak],[(Q(0),Q(11,20)),unit,(Q(".29"),Q(2,5))])
    e,k,u,n,b,_=equations()
    A,B,_,_=data()
    tests=[P(e),-P(e),P(k),-P(k),P(u),-P(u),P(d*n-b/2)]
    for H in [Q(".5854"),Q(".565"),Q(".52"),Q(".46"),Q(".40")]:
        at=P(A0.subs(h,H));bt=P(B0.subs(h,H))
        tests.append(2*bt**2*A-at*B**2)
    print("symmetric zero-penalty trial",cover(tests,[domain[0],unit,unit,box]),flush=True)
def crossing():
    box=(Q(".29359"),Q(".29361"))
    A,B,dd,nn=data()
    e,k,u,n,b,_=equations()
    eq=[P(e),-P(e),P(k),-P(k)]
    loc=(Q(".56"),Q(".57"))
    for x,sign in zip(loc,(1,-1)):
        inequalities=[P(t.as_expr().subs(d,x)) for t in eq+[P(sign*u)]]
        print("bracket zero-penalty root",x,cover(inequalities,[domain[0],unit,unit,box]),flush=True)
    # Ensure the entire bracket is after the activation interface.
    w=q*(D+N*(d-d*d))/2-d*N
    certify("interface before bracket",[E.subs(d,loc[0]),-E.subs(d,loc[0]),-w.subs(d,loc[0])],
            [domain[0],unit,box])
    gap=P(-Q(2,3)+Q(1,100))*dd**2-2*nn*dd*B.diff(s)+nn**2*A.diff(s)
    print("asymmetric partial derivative",cover(eq+[P(u),-P(u),gap],[loc,unit,unit,box]),flush=True)
    print("asymmetric interference",cover(eq+[P(u),-P(u),dd/2-P(d)*nn],[loc,unit,unit,box]),flush=True)
    at=A0.diff(h);bt=2*B0.diff(h)
    zero=B0*at-bt*A0
    gap=(Q(2,3)-Q(1,100))*at**2+4*bt*at*B0.diff(s)-2*bt**2*A0.diff(s)
    print("symmetric partial derivative",cover([sp.Poly(z,h,s) for z in (zero,-zero,gap)],[unit,box]),flush=True)

if __name__=="__main__":
    lower()
    upper()
    crossing()
