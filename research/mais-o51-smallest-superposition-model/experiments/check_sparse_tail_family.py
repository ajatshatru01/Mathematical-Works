"""Two bounded charts for the remaining sparse asymmetric stationary equations."""
from sparse_upper_corner import corner,strip
from check_sparse_normalized_ties import ctx,X,Y,Z,q,H,equations,Q,sp
from bernstein_separation import cover
from functools import lru_cache
from flint import fmpq
D,F,G,W=sp.symbols("D F G W")
def p4(poly):
    rows={}
    for (i,j,k,l,h),v in poly.to_dict().items():
        assert h==0
        rows[i,j,k,l]=Q(int(v.p),int(v.q))
    return sp.Poly.from_dict(rows,(D,F,G,W))
unit=(Q(0),Q(1))
@lru_cache(maxsize=2)
def data(upper):
    if upper:
        a,b=corner()[:2]
        box=[(Q(".25"),Q(1)),(Q(0),Q(35)),(Q(0),Q("2.2")),(Q(0),Q(9))]
        cond=[q*(1-X)-fmpq(1,10),q*Z-X]
    else:
        a,b=[r.compose(X,Y,Z,X*q,H) for r in equations()[:2]]
        def regular(r):
            while not divmod(r,X)[1]:r=r//X
            return r
        a,b=regular(a),regular(b)
        box=[(Q(0),Q(".25")),(Q(0),Q(8)),(Q(0),Q("1.1")),(Q(0),Q("2.5"))]
        cond=[q*X-fmpq(1,10),q*Z-(1-X)]
    return a,b,box,cond
def localize(upper):
    a,b,box,extra=data(upper);box=box.copy()
    tests=[p4(t) for t in (a,-a,b,-b,*extra)]
    for i,sub in [(2,(Q(".34"),Q(".67"))),(1,(Q(".30"),Q("1.05")))]:
        for side in [(box[i][0],sub[0]),(sub[1],box[i][1])]:
            reg=box.copy();reg[i]=side
            print("localize",upper,i,side,cover(tests,reg),flush=True)
        box[i]=sub
    return box
def active(upper):
    a,b,box,extra=data(upper);box=box.copy()
    box[1]=Q(".3"),Q("1.05");box[2]=Q(".34"),Q(".67")
    if upper:box[3]=Q(0),Q(3)
    return [a,-a,b,-b,*extra],box
def test(rows,box):
    return cover(list(map(p4,rows)),box)
def rm(row,fac):
    while row:
        rr,rem=divmod(row,fac)
        if rem:break
        row=rr
    return row
@lru_cache(maxsize=2)
def field(upper):
    a,b,*_=data(upper)
    rho,sigma=(1-X,q) if upper else (X,-q)
    fixed=lambda t:rho*t.derivative(0)+sigma*t.derivative(3)
    ad,bd=fixed(a),fixed(b)
    ay,az=a.derivative(1),a.derivative(2)
    by,bz=b.derivative(1),b.derivative(2)
    j=az*by-ay*bz
    vec=[rho*j,ad*bz-az*bd,ay*bd-ad*by,sigma*j]
    def tangent(r):return sum(v*r.derivative(i) for i,v in enumerate(vec))
    return j,tangent
def regularity(upper):
    a,b,*_=data(upper);rows,box=active(upper);j,tangent=field(upper)
    print("positive projection",upper,test(rows+[j],box),flush=True)
    slack=(X if upper else 1-X)-q*Z
    eq=rows+[slack,-slack]
    dg=tangent(slack)*(-1 if upper else 1)
    # Divide the boundary equation by the chart length only if it divides exactly.
    dg=rm(dg,(1-X) if upper else X)
    print("boundary orientation",upper,test(eq+[dg],box),flush=True)
    if not upper:
        anchor=box.copy();anchor[3]=Q(0),Q(".4")
        for r in [b.derivative(1),a.derivative(2),j]:
            row=r.compose(X*0+fmpq(1,4),Y,Z,q,H)
            print("anchor derivative",test([row],anchor),flush=True)
def tail_order():
    from check_sparse_normalized_ties import cast
    e,k,scale,value,order=corner()
    eq=[e,-e,k,-k,scale,-scale,q*(1-X)-fmpq(1,10),q*Z-X]
    box=active(True)[1]+[(Q(0),Q("2.2"))]
    for side in [(Q(0),Q(".24")),(Q(".76"),Q("2.2"))]:
        reg=box.copy();reg[4]=side
        print("symmetric localization",side,cover(list(map(cast,eq)),reg),flush=True)
    box[4]=(Q(".24"),Q(".76"))
    rows=list(map(cast,[*eq,order[0]]))
    for lo,hi in [(Q(".25"),Q(".60")),(Q(".60"),Q(".85")),(Q(".85"),Q(1))]:
        reg=box.copy();reg[0]=lo,hi
        reg[3]=Q(0),min(Q(3),Q(".1")/(1-hi)) if hi<1 else Q(3)
        print("tail interference order",lo,hi,cover(rows,reg),flush=True)
def fraction(expr1,expr2,upper):
    from check_sparse_normalized_ties import d,f,g,s,h
    from intermediate_clipped_family import convert
    # Homogenize both polynomials to identical substitution denominators.
    pars=[convert(expr.as_expr()) for expr in (expr1,expr2)]
    degree=max(int(p.degrees()[2]) for p in pars)
    Qphys=(1-X)*q if upper else X*q
    den=X*(1-X)
    terms=[]
    for p in pars:
        terms.append(sum(co*X**i*(Qphys*X*Y)**j*(Qphys*Z)**k*
                         den**(degree-k)*(1-Qphys)**l
                         for (i,j,k,l),co in p.to_dict().items()))
    div=terms[0].gcd(terms[1])
    return tuple(t//div for t in terms)


def false_control_root():
    a,b,*_=data(False)
    fixed={D:Q(1,8),W:Q(1,16)}
    e,k=(p4(row).as_expr().subs(fixed) for row in (a,b))
    raw=sp.Matrix([e,k])
    jac=raw.jacobian([F,G])
    hint=sp.nsolve(raw,[F,G],[.5,.5])
    center=[Q(round(float(v)*10**8),10**8) for v in hint]
    pre=jac.subs(dict(zip((F,G),center))).inv()*raw
    box=[(v-Q(1,10**6),v+Q(1,10**6)) for v in center]
    assert all(Q(".34")<lo<hi<Q(".67") for lo,hi in box)
    for i,var in enumerate((F,G)):
        for sign,val in zip((-1,1),box[i]):
            cover([sp.Poly(sign*pre[i].subs(var,val),F,G)],box)
    print("certified physical control root at d=1/8, q=1/128",flush=True)

if __name__=="__main__":
    for upper in (False,True):
        localize(upper)
        regularity(upper)
    tail_order()
    false_control_root()
