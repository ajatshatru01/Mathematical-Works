"""Rebuild the whole closed strip from physical moments and a signed diagonal check."""
from audit_paired_cubic import *
def diagonal_model(tag):
    # Physical moment on independent x,b, followed by logarithmic differentiation.
    strong=tag=='strong';sign=1 if strong else -1
    A=chamber_moment(s,a,-1,b,'++--' if tag=='mixed' else '++-+')
    B=A.diff(a)
    beta=1-h if strong else (1-d*h if tag=='common' else (1-d)*h)
    def row(M):
        X=sign*a*M.diff(a)
        return [sp.Poly(sp.cancel(12*d*d*p.subs({b:beta,a:1/d if strong else d})),s,d,h,domain=sp.ZZ) for p in (M,M.diff(b),M.diff(b,2),X,X.diff(b),sign*a*X.diff(a))]
    m,D,H,X,V,XX=row(A);n,N,G,Y,W,YY=row(B)
    P=(Y*D-X*N)*sign;Z=H*N-G*D;U=V*N-W*D;J=D*N
    lhs=sp.Poly(8*q*d**2,s,d,h);rhs=sp.Poly(24*v*d**2,s,d,h)
    norm=sp.Poly(12*d*d*q,s,d,h,domain=sp.ZZ)
    groups=[[N,D],[N*norm,P,D*n-2*N*m,lhs*D-N*n,rhs*D],
            [N*Z*norm,(XX*N-YY*D)*Z-U**2,J*U-D*Y*Z,D*n*Z-J**2],[Z,U,J]]
    for j,group in enumerate(groups):
        for x in (s,d,h):
            for z in [x,1-x]:
                f=sp.Poly(z,s,d,h,domain=sp.ZZ)
                while all(p.rem(f).is_zero for p in group):group=[p.exquo(f) for p in group]
        groups[j]=group
    @lru_cache(maxsize=128)
    def polys(j,depths):
        def pack(p):
            return R.from_dict({e:int(c)<<sum((degree-i)*n for degree,i,n in zip(deg,e,depths)) for e,c in p.terms()})
        deg=tuple(map(max,zip(*(p.degree_list() for p in groups[j]))))
        return list(map(pack,groups[j]))

    @lru_cache(maxsize=2000)
    def series(j,n,indices,w):
        den,*nums=[p.compose(*(x*r+v for x,r,v in zip(axes,(1,1,w),indices))) for p in polys(j,(n,n,n))]
        def ball(p):return arb(p[e0],sum(abs(t) for t in p.coeffs())-abs(p[e0]))
        b0=den[e0];db=ball(den);assert db>0
        def calc(p):
            a0=p[e0];lin=p*b0-den*a0
            rem=lin*b0-den*sum(lin[k]*x for k,x in zip(basis,axes))
            scale0=[0,arb(1<<n),arb(1<<n)/w]
            R0=ball(rem)/db
            def diff(i):return (ball(rem.derivative(i))-R0*ball(den.derivative(i)))/db
            def partial(i):return (arb(lin[basis[i]])+diff(i))*scale0[i]/b0**2
            def second(i,l):
                tail=ball(rem.derivative(i).derivative(l))-R0*ball(den.derivative(i).derivative(l))
                tail-=diff(i)*ball(den.derivative(l))+diff(l)*ball(den.derivative(i))
                return tail*scale0[i]*scale0[l]/(db*b0**2)
            val0=arb(a0)/b0+(sum(abs(lin[k]) for k in basis)*unit+R0)/b0**2
            v=(val0,partial(1),arb(0) if strong else partial(2))
            if j!=2:return v
            return [v]+[(partial(i),second(i,1),arb(0) if strong else second(i,2)) for i in (1,2)]
        return list(map(calc,nums))
    return series

def signed(f,g,p):
    assert len(p)%4==0
    n=len(p)//4+1
    d0,s0,h0,k0=[int(p[i::4],2) for i in range(4)]
    assert d0+1==1<<(n-1)
    w=abs(h0-k0)+1
    def pair(j):
        return f(j,n,(2*s0+1,2*d0+1,2*h0+1),1),g(j,n,(2*s0+1,2*d0+1,h0+k0+1),w)
    (u,),(v0,)=pair(0)
    slope=div(u[1]-v0[1],u[2]-v0[2])
    def along(t):return flint.arb_poly([t[0],slope*t[2]-t[1]])
    def ratio(x,y):
        v=div(x[0],y[0])
        return flint.arb_poly([v,(x[1]-v*y[1])/y[0]])
    D=flint.arb_poly([arb((2*d0+1,-n),(1,-n)),-1])
    K=flint.arb_poly([arb((h0+k0+1,-n),(w,-n)),slope])
    (x,*_),(z,*_)=pair(1)
    left,right=pair(2)
    def both(i):return along(left[i][0])*along(z)+along(right[i][0])*along(x)
    y=-ratio(both(1),both(2))
    (u,j),(v0,j0)=pair(3)
    dh=along(u)-along(j)*y;dk=K+ratio(along(v0)-along(j0)*y,D)
    def cubic(row,vel):
        return sum(t*(vel*along(r[2])-D*along(r[1])) for t,r in zip((1,2*y,y*y),row))
    return (along(z)*cubic(left,dh)+along(x)*cubic(right,dk))[1]

def audit():
    root=ROOT/'experiments/output'
    files=[root/n for n in ('cross-c910.json','paired-full910.json','diagonal-910a.json')]
    hashes=[hashlib.sha256(p.read_bytes()).hexdigest() for p in files]
    base,full,diag=[json.loads(p.read_text()) for p in files]
    assert full['parent']==hashes[0] and diag['parent']==hashes[1]
    assert not full['queue'] and not diag['pending'] and set(full['pending'])==set(diag['rows'])
    parent=ROOT/'certificates/interior-transverse-regularity-v1.json'
    assert hashlib.sha256(parent.read_bytes()).hexdigest()==base['parent']
    prev=json.loads(parent.read_text())['common']
    def active(p):
        a=p[1::4];j=int(a or '0',2)
        return 32*(j+1)>9*(1<<len(a)) and 32*j<10*(1<<len(a))
    assert not any(map(active,prev['high']))
    outside=prev['high']+[p for p,r in prev['low'].items() if not active(p) or r in ('E','P','R','penalty','gap1','gap2','swap','signal','negative')]
    paths=list(base['rows'])+list(full['rows'])+list(diag['rows'])
    def verify(ps):accounting([dict(path=p) for p in ps],outside)
    verify(paths)
    try:verify(paths[:-1])
    except AssertionError:pass
    else:raise AssertionError
    counts=Counter()
    with stage('diagonal-replay',total=len(diag['rows'])):
        f,g=map(diagonal_model,('strong','common'))
        for i,(p,sign) in enumerate(diag['rows'].items(),1):
            value=signed(f,g,p)
            assert sign==-1 and value<0,p
            if i==1:
                try:assert value>0
                except AssertionError:pass
                else:raise AssertionError
            counts['diagonal']+=1
            if i%25==0:emit('signed',completed=i,total=len(diag['rows']))
    with stage('rebuild-models'):
        f,g=map(models,('strong','common'));a,b=map(differentiated,('strong','common'))
    def check(p,reason,depth=0):
        u=tuple(p[j::4] for j in (1,0,2,3))
        try:
            if reason=='paired':
                try:counts[prove(a,b,u)]+=1;return
                except Loose:pass
            counts[cross_decide(f,g,'common',u)]+=1
        except Empty:counts['infeasible']+=1
        except Loose:
            assert depth<10,p
            for bit in '01':check(p+bit,reason,depth+1)
    rows={**base['rows'],**full['rows']}
    with stage('physical-replay',total=len(rows)):
        for i,(p,reason) in enumerate(sorted(rows.items()),1):
            if reason=='quartic':
                x,y=check_path(p);counts['time']+=x;counts['quartic']+=y
            else:check(p,reason)
            if i%150==0:emit('replay',completed=i,total=len(rows),counts=dict(counts))
    return dict(lower='9/32',upper='5/16',leaves=len(paths),counts=counts,inputs=hashes,parent=base['parent'],missing_rejected=True,opposite_sign_rejected=True,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__,precision=ctx.prec)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/common-band-c910-v1.json';assert not out.exists()
    result=audit();out.write_text(json.dumps(result,indent=2));print(json.dumps(result))
