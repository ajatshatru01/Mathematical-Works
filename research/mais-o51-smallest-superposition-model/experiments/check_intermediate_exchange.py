"""Determine possible winners on the upper part of the low-sparsity gap."""
from check_central_rays import A0,B0,h,P,Q,d,f,g,s,unit,parts,checks
from probe_low_chambers import clean
from bernstein_separation import cover

band=(Q(2,5),Q(".5017"))
def clipped_tests(min_interference=None):
    first=next(x for x in parts(-1,1,f) if x[0]=="++-+")
    second=next(x for x in parts(-1,d*d,g) if x[0]=="++-+")
    _,A,B,D,N=first
    _,A2,B2,D2,N2=second
    A+=A2
    B+=B2
    U=B*D-N*A
    ratio=P(d)*(N*A.diff(d)-2*D*B.diff(d))+2*U
    tests=checks(-1,first,second)[1:]
    rows=[]
    for eq in (N*D2-N2*D,ratio):
        face=P(eq.as_expr().subs(d,1))
        rows.append(((eq-face).exquo(P(d-1)),face.exquo(P(f-g))))
    determinant=rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
    tests.extend([determinant,-determinant])
    for bias in range(30,61,3):
        trial=h,Q(bias,100)
        at,bt=P(A0.subs(*trial)),P(B0.subs(*trial))
        tests.append(4*D*P(d*d)*bt**2-B*(2*N*P(d*d)*at+U))
    if min_interference is not None:
        tests.append(P(min_interference)*D-P(d)*N)
        from check_central_rays import q,v
        for ratio,bias in [(Q(43,100),Q(34,100)),(Q(1,2),Q(37,100)),
                           (Q(3,8),Q(3,10))]:
            sub={d:ratio,f:bias}
            at=P(first[1].as_expr().subs(sub)+v*(ratio**4+ratio**2))
            bt=P(first[2].as_expr().subs(sub)+v*ratio**2)
            tests.append((P(q/3-v)*D-N*B)*(N*P(d*d)*at+ratio**2*U)
                         +N*D*P(d*d)*bt**2)
        for df,dg in [(Q(1,3),-Q(1,4)),(Q(1,3),-Q(1,2)),(Q(1,2),-Q(1))]:
            def diff(z):
                return z.diff(d)+df*z.diff(f)+dg*z.diff(g)
            bad=P(d*d)*(2*D*diff(B)**2-B*(N*diff(diff(A))-2*D*diff(diff(B))))-2*B*U
            tests.append(bad)
    return [clean(row) for row in tests]

def exclude_clipped_asymmetry(sparsities=band,min_interference=None):
    print("clipped asymmetric",sparsities,min_interference,cover(clipped_tests(min_interference),[unit,unit,unit,sparsities]),flush=True)
def affine_family():
    from check_dense_stationary_shape import E, U, N, D, B, q, certify, polynomial, sp
    # Include the interface by allowing equality in weak feasibility.
    weak=d*N-q*(D+N*(d-d*d))/2
    possible=[E,-E,-U,weak,q*D/3-N*B]
    half=Q(11,20)
    wide=(Q(1,4),band[1])
    certify("outer ratio",possible,[(half,Q(1)),unit,wide])
    domain=[(Q(0),half),unit,wide]
    for name,row in [("left",-E.subs(f,0)),("right",E.subs(f,1))]:
        certify(name,[row],domain)
    certify("bias slope",[E,-E,E.diff(f)],domain)
    V=sp.cancel((U-q*d*E/72)/d**2)
    poly=lambda e:sp.Poly(e,d,f,s)
    e,n,x=map(poly,(E,N,V))
    def tangent(z):
        return e.diff(f)*z.diff(d)-e.diff(d)*z.diff(f)
    decreasing=x*tangent(n)-n*tangent(x)
    print("strictly decreasing penalty",cover([e,-e,decreasing],domain),flush=True)
    zero_tests=[E,-E,V,-V,weak]
    certify("zero-penalty exclusion",zero_tests,[domain[0],unit,band])
def symmetric_magnitude(sparsities=band, lower=Q(3,7)):
    from check_central_rays import q,v,sp
    from check_symmetric_threshold_band import cover as tensor_cover
    tie=sp.cancel((2*q/3-v)*A0.diff(h)-4*B0.diff(h)*B0)
    gap=sp.cancel(2*B0.diff(h)-lower*A0.diff(h))
    print("symmetric separation",tensor_cover([sp.Poly(z,h,s) for z in (tie,-tie,gap)],[unit,sparsities]),flush=True)


def low_separation():
    from check_dense_stationary_shape import E,U,N,D,q,certify
    low=(Q(1,4),Q(2,5))
    weak=d*N-q*(D+N*(d-d*d))/2
    certify("affine interference",[E,-E,-U,weak,D/2-d*N],[(Q(0),Q(11,20)),unit,low])
    symmetric_magnitude(low,Q(1,2))
    exclude_clipped_asymmetry(low,Q(1,2))
    first=next(x for x in parts(-1,1,f) if x[0]=="++-+")
    tests=clipped_tests()+[P(d)*first[4]-Q(1,2)*first[3]]
    for interval in [(Q(0),Q(9,25)),(Q(2,3),Q(1))]:
        print("clipped ratio",interval,cover(tests,[interval,unit,unit,low]),flush=True)

if __name__=="__main__":
    from probe_dense_finite_bias import proof
    proof("++--",(Q(1,4),band[1]))
    exclude_clipped_asymmetry()
    symmetric_magnitude()
    affine_family()
    low_separation()
