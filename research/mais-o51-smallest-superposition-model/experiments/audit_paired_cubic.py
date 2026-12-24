"""Independent centered derivative replay from physical moments."""
from audit_signal_free import *
from itertools import combinations
def differentiated(tag):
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
    @lru_cache(maxsize=24000)
    def series(j,paths):
        depths=tuple(len(p)+1 for p in paths)
        sub0=[x+2*int(p,2)+1 for x,p in zip(axes,paths)]
        den,*nums=[poly.compose(*sub0) for poly in polys(j,depths)]
        def ball(f):
            a0=f[e0]
            return arb(a0, sum(abs(t) for t in f.coeffs())-abs(a0))
        db=ball(den)
        if db<0:raise Empty
        if not db>0:raise Loose
        c=den[e0];output=[]
        for num in nums:
            r=num[e0];linear_part=num*c-den*r
            coefficients=[linear_part[key] for key in basis]
            err=linear_part*c-sum(t*x for t,x in zip(coefficients,axes))*den
            assert err[e0]==0 and not any(err[key] for key in basis)
            delta=ball(err)/db
            slopes=[arb(t)/c**2 for t in coefficients]
            slopes.insert(3 if strong else 2,arb(0))
            bound=linear(arb(r)/c+delta/c**2,slopes)
            if j==2:
                partial=[]
                for i in (1,2):
                    t=err.derivative(i)
                    L=sum(t[key]*x for key,x in zip(basis,axes))
                    tail=ball(c*t-den*L)/c-delta*ball(den.derivative(i))
                    slopes=[arb(t[key])/c**3 for key in basis]
                    slopes.insert(3 if strong else 2,arb(0))
                    partial.append(scale(linear((arb(coefficients[i])+tail/db)/c**2,slopes),1<<depths[i]))
                output.append((bound,partial))
            else:output.append(bound)
        return output
    return series


def reciprocal_ratio(u,v):
    m=v[0].mid()
    t=div(u[0].mid(),m).mid()
    residual=sub(u,scale(v,t))
    error=div(val(residual)*(m-val(v)),m*val(v))
    return add((t+error,0,0,0,0),scale(residual,1/m))

def prove(f,g,p,tag='common'):
    s0,d0,h0,k0=p
    def pair(j):return f(j,(s0,d0,h0)),g(j,(s0,d0,k0))
    (t,),(u,)=pair(0);e=sub(t,u)
    (x,_,_,_),(z,_,_,_)=pair(1)
    first,second=pair(2)
    def weighted(l,r):return add(product(l,z),product(r,x))
    A,B,C=[weighted(l[0],r[0]) for l,r in zip(first,second)]
    det=sub(product(A,C),product(B,B))
    y=reciprocal_ratio(scale(B,-1),C)
    def var(bits,j):
        return linear(arb((2*int(bits,2)+1,-1-len(bits))),[arb((int(i==j),-1-len(bits))) for i in range(4)])
    D=var(d0,1);K=var(k0,3)
    (u,j),(v0,j0)=pair(3)
    dh=sub(u,product(j,y));dk=sub(v0,product(j0,y))
    velocity=add(K,reciprocal_ratio(dk,D)) if tag=='common' else reciprocal_ratio(sub(scale(dk,-1),product(D,K)),sub((arb(1),0,0,0,0),D))
    def direction(t,w):
        a,b=t[1]
        return sub(product(b,w),product(a,D))
    terms=[weighted(direction(l,dh),direction(r,velocity)) for l,r in zip(first,second)]
    F=add(terms[0],product(y,add(scale(terms[1],2),product(y,terms[2]))))
    if not reduce_on(F,e).contains(0):return 'cubic'
    for i,j in combinations(range(1,5),2):
        w=e[i]*det[j]-e[j]*det[i]
        if w.contains(0):continue
        a=((F[i]*det[j]-F[j]*det[i])/w).mid()
        b=((e[i]*F[j]-e[j]*F[i])/w).mid()
        if not val(sub(F,add(scale(e,a),scale(det,b)))).contains(0):return 'joint'
    raise Loose

def verify():
    parent=ROOT/'experiments/output/cross-c910.json'
    pilot=ROOT/'experiments/output/paired-pilot1.json'
    data=json.loads(pilot.read_text())
    paths=json.loads(parent.read_text())['pending']
    assert len(set(paths))==len(paths)==154 and data['parent']==hashlib.sha256(parent.read_bytes()).hexdigest()
    def validate(rows):
        assert rows==dict.fromkeys(paths,'paired')
    validate(data['rows'])
    try:validate(dict(list(data['rows'].items())[1:]))
    except AssertionError:pass
    else:raise AssertionError
    with stage('derive-physical-moments'):
        f=differentiated('strong');g=differentiated('common')
        row=json.loads((ROOT/'certificates/interior-cusp-examples-v1.json').read_text())['rows']
        ex=next(r for r in row if r['code']!='++--')
        x,t,y,z=[sp.Rational(a)*b for a,b in zip(ex['center'][:4],ex['factors'])]
        neg=tuple(format(int(a*2**18),'018b') for a in (sp.Rational(ex['S']),x,y,z/x))
        try:prove(f,g,neg)
        except Loose:pass
        else:raise AssertionError('false singularity exclusion')
    counts=Counter()
    with stage('verify-paired',total=len(paths)):
        for i,p in enumerate(paths,1):
            counts[prove(f,g,tuple(p[j::4] for j in (1,0,2,3)))]+=1
            if i%20==0 or i==len(paths):emit('verified',completed=i,total=len(paths),counts=dict(counts))
    return dict(counts=counts,missing_rejected=True,cusp_rejected=True,parent=data['parent'],pilot=hashlib.sha256(pilot.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,precision=ctx.prec)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/paired-cubic-154-v1.json';assert not out.exists()
    result=verify();out.write_text(json.dumps(result,indent=2));print(json.dumps(result))
