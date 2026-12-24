"""Large-interference stationary comparison through the central equal-importance phase."""
from check_intermediate_disappearance import sp,Q,d,f,g,s,h,a,b,q,v,unit,chamber_moment,positive_cover
from check_symmetric_threshold_band import cover
from bernstein_separation import cover as separate

axes=(d,f,g,s)
band=(Q(1,2),Q(".76339"))
dmin=Q(1,50)
tmin=Q(".577")
P=lambda e:sp.Poly(e,*axes)
M0=chamber_moment(s,a,-1,h,"++-+")
A0=M0.subs(a,1)
B0=sp.diff(M0,a).subs(a,1)/2


def parts(sign,alpha,coord):
    corners=(0,alpha,sign*d,alpha+sign*d)
    cuts=sorted((-sp.sympify(x) for x in corners),key=lambda x:x.subs(d,Q(1,2)))
    result=[]
    for l,r in zip(cuts,cuts[1:]):
        code="".join("+" if ((l+r)/2+x).subs(d,Q(1,2))>0 else "-" for x in corners)
        m=chamber_moment(s,a,sign*d,b,code)
        beta=sp.diff(m,a)/2
        sub={a:alpha,b:l+(r-l)*coord}
        vals=[sp.cancel(t.subs(sub)) for t in [m,beta,sp.diff(m,b),2*sp.diff(beta,b)]]
        result.append((code,*map(P,vals)))
    result.append(("++++",P(v*(alpha**2+d*d)),P(v*alpha),None,None))
    return result


def checks(sign,first,second):
    ca,A1,B1,D1,N1=first
    cb,A2,B2,D2,N2=second
    D,N=(D1,N1) if D1 is not None else (D2,N2)
    C=P(2*q/3+(int(ca=="++++")+int(cb=="++++"))*(v-q/3))
    A,B=A1+A2,B1+B2
    dd=P(d)
    rlam=B*D-N*A
    balance=dd*(N*A.diff(d)-2*D*B.diff(d))+2*rlam
    tests=[tmin*D-dd*N,(C-P(v))*D-N*B,-rlam,balance,-balance]
    for Bi,Ni in ((B1,N1),(B2,N2)):
        if Ni is not None:
            tests.append(P(q/3-v)-50*Bi)
    if N1 is not None and N2 is not None:
        biases=D2*N1-D1*N2
        tests.extend([biases,-biases])
    # A feasible symmetric bias and its optimal positive scale give a strict improvement.
    for hm in map(Q,(".04",".09",".15",".21",".28")):
        Atrial=P(A0.subs(h,hm)); Btrial=P(B0.subs(h,hm))
        comparison=((C-P(2*q/3))*D-N*B)*(2*N*dd**2*Atrial+rlam)+4*N*D*dd**2*Btrial**2
        tests.append(comparison)
    return tests


def verify():
    for sign in (-1,1):
        for p1 in parts(sign,1,f):
            for p2 in parts(sign,d*d,g):
                ca,cb=p1[0],p2[0]
                if ca==cb=="++++" or sign==-1 and ca==cb=="++-+":
                    continue
                tests=checks(sign,p1,p2)
                checker=separate if sign==-1 and (ca,cb)==('++-+','++--') else cover
                print(sign,ca,cb,checker(tests,[(dmin,Q(1)),unit,unit,band]),flush=True)


def symmetric_pair():
    p1=next(z for z in parts(-1,1,f) if z[0]=="++-+")
    p2=next(z for z in parts(-1,d*d,g) if z[0]=="++-+")
    tests=checks(-1,p1,p2)
    _,A1,B1,D1,N1=p1
    _,A2,B2,D2,N2=p2
    A,B=A1+A2,B1+B2
    balance=P(d)*(N1*A.diff(d)-2*D1*B.diff(d))+2*(B*D1-N1*A)
    biases=D2*N1-D1*N2
    rows=[]
    for eq in (biases,balance):
        face=P(eq.as_expr().subs(d,1))
        rows.append(((eq-face).exquo(P(d-1)),face.exquo(P(f-g))))
    det=rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
    tests.extend([det,-det])
    # Tighter symmetric bias witnesses where asymmetry is weak.
    for hm in map(Q,(".02",".06",".11",".13",".17",".19",".23",".25")):
        AT=P(A0.subs(h,hm)); BT=P(B0.subs(h,hm)); dd=P(d)
        tests.append(4*D1*dd**2*BT**2-B*(2*N1*dd**2*AT+B*D1-N1*A))
    print("large symmetric chamber",separate(tests,[(dmin,Q(1)),unit,unit,band]),flush=True)


def threshold_interference():
    Ah=sp.diff(A0,h); Bh=sp.diff(B0,h)
    tie=sp.cancel((2*q/3-v)*Ah-4*Bh*B0)
    gap=sp.cancel(2*Bh-tmin*Ah)
    print("threshold magnitude",cover([sp.Poly(e,h,s) for e in (tie,-tie,gap)],[unit,band]))
    positive_cover([sp.Poly(Q(24,26)**2-(1-3*q/4),s)],[band])


if __name__=="__main__":
    threshold_interference()
    symmetric_pair()
    verify()
