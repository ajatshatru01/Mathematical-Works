"""Stationarity and independent-witness tests for finite weak biases in the dense band."""
from check_central_rays import *
from probe_low_chambers import clean
from bernstein_separation import cover
from unified_loss import chamber_loss

def proof(code,band):
    one=next(z for z in parts(-1,1,f) if z[0]=="++-+")
    two=next(z for z in parts(-1,d*d,g) if z[0]==code)
    _,A1,B1,D,N=one
    _,A2,B2,D2,N2=two
    A,B=A1+A2,B1+B2
    test=checks(-1,one,two)[1:]
    weak=d*(1-d)*g if code=="++--" else d*(1-d+d*g)
    test.append(P(q/2)*(D-N*P(d*d))-N*P(weak))
    # Rational witness from the dense all-regularizations theorem; its
    # unregularized energy and penalty slope are compared at the proposed lambda.
    t=Q(".344")+Q(".30")*s
    alpha=Q(7,8);bias=Q(".2325")-Q(".14")*s
    E=chamber_loss(s,alpha,-t,bias,"++-+")+v*((1-t*t/alpha)**2+t*t)
    U=B*D-N*A
    energy,den=sp.fraction(sp.cancel(2*q/3-E))
    assert all(c>=0 for c in sp.Poly(den,s).all_coeffs()) and den.subs(s,0)>0
    test.append(N*P(d*d)*(P(energy)*D-P(den)*N*B)-P(den*t*t)*U*D)
    if code=="++-+":
        K=P(d)*(N*A.diff(d)-2*D*B.diff(d))+2*U
        rows=[]
        for eq in (N*D2-N2*D,K):
            face=P(eq.as_expr().subs(d,1))
            rows.append(((eq-face).exquo(P(d-1)),face.exquo(P(f-g))))
        determinant=rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
        test.extend([determinant,-determinant])
    print(code,band,cover([clean(t) for t in test],[unit,unit,unit,band]),flush=True)

if __name__=="__main__":
    for code in ("++--","++-+"):
        proof(code,(Q(0),Q(1,4)))


