"""Certified isolation in a tube about the singular seam using a quadratic comparison path."""
from singular_local import *
def series(p,at,vec,acc):
    res=[I(0) for _ in range(2*p.total_degree()+1)]
    for e,c in p.terms():
        row=[I(c)]
        for i,count in enumerate(e):
            for _ in range(count):
                row=[a*at[i]+b*vec[i]+c*acc[i] for a,b,c in zip(row+[I(0)]*2,[I(0)]+row+[I(0)],[I(0)]*2+row)]
        for j,x in enumerate(row):res[j]=res[j]+x
    return res
def tube(code):
    key=(0,code);p=gap(key);sign=1 if code=='++-+' else -1
    at=[I(x-radius,x+radius) for x in center];at.insert(2,I(int(sign<0)))
    a,b,c,u,v=[jet(p.diff(i).diff(j),at,[0]*6,0) for i,j in [(d,d),(d,f),(f,f),(d,g),(f,g)]]
    det=a*c-b*b;assert a.a>0 and det.a>0
    solve=lambda u,v:[(b*v-c*u)/det,(b*u-a*v)/det]
    vec=solve(u*sign,v*sign)+[I(sign),I(0),I(0),I(0)]
    acc=solve(*[jet(p.diff(i),at,vec,2) for i in (d,f)])+[I(0)]*4
    P,X,Y=[series(poly,at,vec,acc) for poly in (p,p.diff(d),p.diff(f))]
    assert all(t.a<=0<=t.b for t in P[:3]+X[:3]+Y[:3])
    assert P[3].a>0
    for j in range(5,25):
        r=Q(1,2**j);width=Q(1,64)
        if max(vec[i].bound()*r+acc[i].bound()*r*r for i in range(2))>=width:continue
        box=[(nearest(x)-width-Q(1,10**20),nearest(x)+width+Q(1,10**20)) for x in center[:2]]+([(0,r)] if sign>0 else [(1-r,1)])
        def bounds(poly):
            e=sum(abs(c)*sum(t[3:]) for t,c in poly.terms())*Q(1,10**32)
            z=sp.Poly(poly.as_expr().subs(dict(zip((W,L,V),map(nearest,center[2:])))),*A)
            table,den=coefficients(z,box,with_scale=True)
            return I(Q(int(table.min()),den)-e,Q(int(table.max()),den)+e)
        aa,bb,cc=[bounds(p.diff(i).diff(k)) for i,k in [(d,d),(d,f),(f,f)]]
        m=(aa*cc-bb*bb).a/(aa+cc).b
        if m<=0 or aa.a<=0 or cc.a<=0:continue
        def tail(poly):return sum(x.bound()*r**i for i,x in enumerate(poly[3:]))
        cubic=P[3].a-r*tail(P[1:]);lower=cubic-r**3*(tail(X)**2+tail(Y)**2)/(2*m)
        print(code,'radius',r,'curvature',float(m),'lower',float(lower),flush=True)
        if lower>0:return dict(code=code,r=str(r),width=str(width),m=str(m),lower=str(lower))
    raise AssertionError('tube unresolved')
if __name__=='__main__':
    with stage('quadratic-tube'):
        rows=[tube(code) for code in ('++--','++-+')]
        path=ROOT/'experiments/output/singular-tube-v1.json'
        assert not path.exists();path.write_text(json.dumps(rows))
