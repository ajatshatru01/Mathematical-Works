"""Replay scalar Schur and gradient bounds from the chamber moments, independent of the search."""
from audit_common_low import check_path
from nonaffine_schur import ROOT,sp,s,d,h,a,b,q,v,chamber_moment,flint,stage,emit
from replay_affine_exact_cover import accounting
from flint import arb,ctx
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json,hashlib,sys,platform
ctx.prec=224
unit=arb(0,1)
R=flint.fmpz_mpoly_ctx.get(['u','v','w'])
axes=R.gens()
e0=(0,0,0)
basis=[tuple(int(i==j) for j in range(3)) for i in range(3)]
class Loose(Exception):pass
def div(x,y):
    if y.contains(0):raise Loose
    return x/y
def linear(c,g):return (c,*g)
def add(x,y):return tuple(i+j for i,j in zip(x,y))
def scale(x,y):return tuple(i*y for i in x)
def sub(x,y):return add(x,scale(y,-1))
def width(x):return sum(abs(i) for i in x[1:])
def val(x):return x[0]+unit*width(x)
def product(x,y):
    return linear(x[0]*y[0]+unit*width(x)*width(y),[u*y[0]+v*x[0] for u,v in zip(x[1:],y[1:])])
def reduce_on(f,e):
    w=val(f)
    for i in range(1,5):
        if e[i].contains(0):continue
        new=val(sub(f,scale(e,(f[i]/e[i]).mid())))
        if not w.overlaps(new):raise Empty
        w=w.intersection(new)
    return w
class Empty(Exception):pass
def models(tag):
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
    groups=[[N,D],[P,D*n-2*N*m,lhs*D-N*n,rhs*D],
            [P*Z,(XX*N-YY*D)*Z-U**2,J*U-D*Y*Z,D*n*Z-J**2],[Z,U,J]]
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
                partial=[(arb(coefficients[i])+(ball(err.derivative(i))-delta*ball(den.derivative(i)))/db)*(1<<(depths[i]))/c**2 for i in (1,2)]
                output.append((bound,partial))
            else:output.append(bound)
        return output
    return series
def decision(f,g,tag,paths,shrink=True):
    s0,d0,h0,k0=paths
    def pair(j):return f(j,(s0,d0,h0)),g(j,(s0,d0,k0))
    (t,),(u,)=pair(0);e=sub(t,u)
    if not val(e).contains(0):return 'bias'
    if shrink and not e[4].contains(0):
        K=-val(e[:-1])/e[4]
        if K<0 or K>0:return decision(f,g,tag,(s0,d0,h0,k0+('1' if K>0 else '0')),False)
    on=lambda z:reduce_on(z,e)
    (a,c,b),(l,r,m)=pair(1)
    if on(add(a,l))<0:return 'penalty'
    if any(on(sub(add(c,r),v))>0 for v in (b,m)):return 'axis'
    first,second=pair(2)
    A,B,C=[add(x[0],y[0]) for x,y in zip(first,second)]
    if on(A)<0 or on(C)<0:return 'negative'
    if not on(sub(product(A,C),product(B,B))).contains(0):return 'det'
    center=div(-B[0].mid(),C[0].mid())
    cross=add(B,scale(C,center));angle=add(A,scale(add(B,cross),center))
    if on(angle)<0:return 'negative-fold'
    if not on(sub(product(angle,C),product(cross,cross))).contains(0):return 'centered-det'
    y=center-div(on(cross),on(C))
    (u,j),(v0,j0)=pair(3)
    dx=lambda p:arb(int(p,2)).union(arb(int(p,2)+1))/(1<<len(p))
    D=dx(d0);K=dx(k0)
    dh=on(sub(u,scale(j,y)));dk=on(sub(v0,scale(j0,y)))
    velocity=K+div(dk,D) if tag=='common' else div(-dk-D*K,1-D)
    deriv=arb(0)
    for i,t in enumerate((1,2*y,y*y)):
        u0,p=first[i][1];v0,r=second[i][1]
        deriv+=t*(p*dh+r*velocity-D*(u0+v0))
    if not deriv.contains(0):return 'cubic'
    raise Loose
def audit(name):
    root=ROOT/'experiments/output'
    src=root/f'common-joint-{name}.json'
    data=json.loads(src.read_text());assert not data['pending'] and not data['stack']
    lo,hi=data['lo'],data['hi'];assert 0<lo<hi<=14
    parent=ROOT/'certificates/interior-transverse-regularity-v1.json'
    assert data['parent']==hashlib.sha256(parent.read_bytes()).hexdigest()
    base=json.loads(parent.read_text())['common']
    def inside(p):
        b=p[1::4];l=int(b or '0',2)
        return (l+1)*32>lo*2**len(b) and l*32<hi*2**len(b)
    assert not any(inside(p) for p in base['high'])
    todo={p for p,r in base['low'].items() if inside(p) and r not in ('E','P','R','penalty','gap1','gap2','swap','signal','negative')}
    assert sorted(todo)==sorted(data['roots']) and data['done']==len(todo)
    def verify(paths):
        accounting([dict(path=p) for p in paths],list(set(base['low'])-todo)+base['high'])
    rows=data['rows'];verify(rows)
    try:verify(list(rows)[1:])
    except AssertionError:pass
    else:raise AssertionError('missing witness accepted')
    with stage('moment-jets'):
        f=models('strong');g=models('common')
    counts=Counter()
    def verify_cell(p,depth=0):
        try:
            why=decision(f,g,'common',tuple(p[i::4] for i in (1,0,2,3)))
            counts[why]+=1
        except Empty:counts['infeasible']+=1
        except Loose:
            assert depth<8,p
            for bit in '01':verify_cell(p+bit,depth+1)
    with stage('independent-check',total=len(rows)):
        for i,(p,kind) in enumerate(sorted(rows.items()),1):
            if kind in ('quartic','time'):
                a,b=check_path(p);counts['time']+=a;counts['quartic']+=b
            else:verify_cell(p)
            if i%100==0:emit('audit-progress',completed=i,total=len(rows),counts=dict(counts))
    return dict(lower=str(sp.Rational(lo,32)),upper=str(sp.Rational(hi,32)),status='strict common/common singular global winners excluded',leaves=len(rows),roots=len(todo),counts=counts,missing_leaf_rejected=True,parent=data['parent'],input_hash=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/f'certificates/common-band-{sys.argv[1]}-v1.json';assert not out.exists()
    out.write_text(json.dumps(audit(sys.argv[1]),indent=2))
