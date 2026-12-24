"""Reconstruct model, check exact contraction, Arb Taylor bounds and all six charts."""
from singular_global import ROOT,src,center,radius,Q,W,L,V,d,f,g,A,X,stage,sp,json,hashlib,contraction
from unified_loss import chamber_loss
from integer_bernstein_cover import coefficients
from flint import arb,arb_poly,ctx
import flint,numpy as np,platform
from math import comb
from functools import lru_cache
ctx.prec=256
S=Q(4,5);q=1-S;var=q/3-q**2/4
def rat(x):
    x=Q(x);return arb(int(x.p))/arb(int(x.q))
def model(key):
    orient,code=key;m,n=(W,1) if orient else (1,W)
    r=sp.Symbol('rho')
    J=m*chamber_loss(S,r,-r*d,r*d*f,'++-+')+2*L*r*r*d*d
    if code=='++++':J+=n*var*((1-r*d*d)**2+(r*d)**2)
    else:
        beta=d*(1-d)*g if code=='++--' else d*(1-d+d*g)
        J+=n*chamber_loss(S,r*d*d,-r*d,r*beta,code)
    p=sp.Poly(sp.cancel(J-V),r)
    return sp.Poly(p.nth(0)*p.nth(2)-p.nth(1)**2/4,*A,W,L,V),p
def rootcheck(p,physical):
    H=sp.hessian(p.as_expr(),A)
    eq=[p.as_expr(),*[p.as_expr().diff(i) for i in A],H.det(method='domain-ge')]
    eq=[sp.Poly(z.subs(g,0),*X) for z in eq]
    assert all(radius<z<1-radius for z in center)
    assert center[4]+radius<(center[2]-radius)*var
    contraction(eq,center,radius)
    bad=center.copy();bad[4]+=Q(1,10**10)
    try:contraction(eq,bad,radius)
    except ValueError:pass
    else:raise AssertionError('false loss accepted')
    vals={x:rat(z)+arb(0,rat(radius)) for x,z in zip(X,center)};vals[g]=arb(0)
    def evaluate(z):
        return sum(rat(c)*__import__('math').prod(vals[x]**i for x,i in zip((*A,W,L,V),e)) for e,c in sp.Poly(z,*A,W,L,V).terms())
    T=evaluate(physical.nth(2));B=-evaluate(physical.nth(1))/2
    assert T>0 and B>0
    return str(B/T)
def checktube(p,code,row):
    r=Q(row['r']);width=Q(row['width']);assert 0<r<1 and width==Q(1,64)
    sign=1 if code=='++-+' else -1
    fixed=[rat(z)+arb(0,rat(radius)) for z in center];fixed.insert(2,arb(int(sign<0)))
    def compose(poly,values):
        powers=[[arb_poly([1])] for _ in values]
        for j,n in enumerate(poly.degree_list()):
            for _ in range(n):powers[j].append(powers[j][-1]*values[j])
        out=arb_poly([])
        for e,c in poly.terms():
            term=arb_poly([rat(c)])
            for j,i in enumerate(e):
                if i:term*=powers[j][i]
            out+=term
        return out
    def path(v):
        return [arb_poly([a,*b]) for a,b in zip(fixed,v)]
    base=path([[]]*6)
    aa,bb,cc=[compose(p.diff(i).diff(j),base)[0] for i,j in [(d,d),(d,f),(f,f)]]
    det=aa*cc-bb**2;assert aa>0 and det>0
    curve=[[],[],[sign],[],[],[]]
    for power in (1,2):
        u,v=[compose(p.diff(i),path(curve))[power] for i in (d,f)]
        curve[0].append((bb*v-cc*u)/det);curve[1].append((bb*u-aa*v)/det)
    for a,b in curve[:2]:assert abs(a)*rat(r)+abs(b)*rat(r)**2<rat(width)
    # Prove Hessian >= 1/50 by interval Bernstein coefficient bounds.
    box=[(z-width-radius,z+width+radius) for z in center[:2]]+([(0,r)] if sign>0 else [(1-r,1)])
    def hb(i,j):
        poly=p.diff(i).diff(j);approx=[Q(round(z*10**22),10**22) for z in center[2:]]
        err=sum(abs(c)*sum(e[3:]) for e,c in poly.terms())*Q(1,10**22)
        pp=sp.Poly(poly.as_expr().subs(dict(zip((W,L,V),approx))),*A)
        table,den=coefficients(pp,box,with_scale=True)
        return Q(int(table.min()),den)-err,Q(int(table.max()),den)+err
    a,b,c=hb(d,d),hb(d,f),hb(f,f);m=Q(1,50)
    assert a[0]>m and c[0]>m and (a[0]-m)*(c[0]-m)>max(map(abs,b))**2
    F,U,Z=[compose(poly,path(curve)) for poly in (p,p.diff(d),p.diff(f))]
    assert all(poly[i].contains(0) for poly in (F,U,Z) for i in range(3))
    def tail(poly,start):return sum(abs(poly[i])*rat(r)**(i-start) for i in range(start,len(poly)))
    lower=F[3]-rat(r)*tail(F,4)-rat(r)**3*(tail(U,3)**2+tail(Z,3)**2)/(2*rat(m))
    assert lower>0 and -F[3]<0
    return str(lower)
@lru_cache(None)
def matrices(n):
    left=np.array([[comb(i,j)*2**(n-i) if j<=i else 0 for j in range(n+1)] for i in range(n+1)],dtype=object)
    return left,left[::-1,::-1]
def replay(key,p,row,tube):
    assert not row['pending']
    # Decreasing importance/penalty and increasing target gives a lower loss difference.
    w,l,v=center[2:]
    sub={W:w-radius,L:l-radius,V:v+radius}
    low=sp.Poly(p.as_expr().subs(sub),*A)
    table=coefficients(low,[(0,1)]*3)
    paths=row['rows'];seen=set();dim=2 if key[1]=='++++' else 3
    def visit(path,t):
        if path in paths:
            seen.add(path)
            if paths[path]=='gap':assert t.min()>0
            else:
                assert paths[path]=='tube' and tube
                for j,(z,bound) in enumerate(zip([*center[:2],int(key[1]=='++--')],[Q(tube['width'])]*2+[Q(tube['r'])])):
                    bits=path[j::dim];lo=Q(int(bits or '0',2),2**len(bits));hi=lo+Q(1,2**len(bits))
                    assert max(abs(z-lo),abs(z-hi))+(radius if j<2 else 0)<=bound
            return
        assert len(path)<76
        axis=len(path)%dim
        for bit,M in enumerate(matrices(t.shape[axis]-1)):
            visit(path+str(bit),np.moveaxis(np.tensordot(M,t,axes=(1,axis)),0,axis))
    visit('',table);assert seen==set(paths)
    return len(seen)
def run():
    tube_path=ROOT/'experiments/output/singular-tube-v1.json';cover_path=ROOT/'experiments/output/singular-gap-cover-v1.json'
    tubes={(0,r['code']):r for r in json.loads(tube_path.read_text())}
    cover=json.loads(cover_path.read_text());rows={tuple(r['key']):r for r in cover['charts']}
    assert len(rows)==6 and len(tubes)==2
    proof=[];digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    assert cover['root_sha256']==digest(src) and cover['tube_sha256']==digest(tube_path)
    with stage('seam-physical-identity'):
        common,ph=model((0,'++-+'));mixed,_=model((0,'++--'))
        # g_common=(1-d)*(g_mixed-1)/d
        diff=sp.cancel(common.as_expr().subs(g,(1-d)*(g-1)/d)-mixed.as_expr())
        assert all(sp.cancel(diff.diff(g,i).subs(g,1))==0 for i in range(3))
        assert sp.cancel(diff.diff(g,3).subs(g,1))!=0
        rho=rootcheck(common,ph)
    for key,row in rows.items():
        with stage('independent-tube-and-cover',chart=str(key)):
            p,_=model(key);tube=tubes.get(key)
            bound=checktube(p,key[1],tube) if tube else None
            n=replay(key,p,row,tube)
            proof.append(dict(key=key,leaves=n,adjusted_cubic_lower=bound))
            print(key,n,bound,flush=True)
    return dict(status='verified isolated singular global winner on mixed/common seam',S='4/5',root=json.loads(src.read_text()),rho=rho,charts=proof,orbits=1,configurations=2,physical_nullity=1,displaced_loss_rejected=True,inputs={p.name:digest(p) for p in (src,tube_path,cover_path,ROOT/'experiments/audit_singular_winner.py')},python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__)
if __name__=='__main__':
    assert __debug__
    path=ROOT/'certificates/singular-interface-winner-v1.json';assert not path.exists()
    path.write_text(json.dumps(run(),indent=2)+'\n')
