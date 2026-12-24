"""Implicit bias contraction and a cubic test via derivatives of two scalar Schur forms."""
from ordinary_joint_affine import *
ring=flint.fmpz_mpoly_ctx.get(['u','v','w'])
xyz=ring.gens()
zero=(0,0,0);keys=((1,0,0),(0,1,0),(0,0,1))
class Wide(Exception):pass
def size(p):return sum(map(abs,p.coeffs()))
def span(p):return arb(p[zero],size(p)-abs(p[zero]))
def divide(a,b):
    if b.contains(0):raise Wide
    return a/b
def rational(p,q0,strong,derivs):
    # Exact first order Taylor polynomial, followed by a rigorous residual.
    b=q0[zero];a=p[zero];den=span(q0)
    if not b or den.contains(0):raise Wide
    grad=[b*p[key]-a*q0[key] for key in keys]
    rem=p*(b*b)-q0*(a*b+sum(v*x for v,x in zip(grad,xyz)))
    assert not rem[zero] and all(not rem[key] for key in keys)
    err=span(rem)/den
    V=[arb(v)/(b*b) for v in grad]
    V.insert(3 if strong else 2,arb(0))
    form=Form((arb(a*b)+err)/(b*b),V)
    if not derivs:return form
    return form,tuple((arb(grad[i])+(span(rem.derivative(i))-err*span(q0.derivative(i)))/den)/(b*b) for i in (1,2))
def prepare(tag):
    D,N,P,Z,A,B,C,pen,gap,axis,U,J=polys(tag)
    groups=[[N,D],[P,pen,gap,axis],[Z,U,J],[P*Z,A,B,C]]
    def cancel(group):
        common=group[0]
        for p in group[1:]:common=common.gcd(p)
        for t in (s,d,h,1-s,1-d,1-h):
            f=sp.Poly(t,s,d,h,domain=sp.ZZ)
            while common.rem(f).is_zero:
                common=common.exquo(f);group=[p.exquo(f) for p in group]
        return group
    groups=[cancel(g) for g in groups]
    @lru_cache(maxsize=30)
    def scaled(depths,j):
        ps=groups[j]
        degree=max(sum(a*b for a,b in zip(e,depths)) for p in ps for e,c in p.terms())
        return [ring.from_dict({e:int(c)<<(degree-sum(a*b for a,b in zip(e,depths))) for e,c in p.terms()}) for p in ps]
    @lru_cache(maxsize=14000)
    def fetch(axes,j):
        depths=tuple(r+1 for i,r in axes)
        shift=[x+2*i+1 for x,(i,r) in zip(xyz,axes)]
        den,*nums=[p.compose(*shift) for p in scaled(depths,j)]
        if span(den)<0:return 'negative'
        try:return [rational(p,den,tag=='strong',j==3) for p in nums]
        except Wide:return None
    return fetch
def coord(i,r):return arb((2*i+1,-r-1),(1,-r-1))
def test(fs,tag,box,controls=False,split=True):
    S,D,H,K=box
    def pair(j):
        a=fs['strong']((S,D,H),j);b=fs[tag]((S,D,K),j)
        if a=='negative' or b=='negative':raise ValueError('signal')
        if a is None or b is None:raise Wide
        return a,b
    try:
        (t,),(u,)=pair(0);e=t-u
        if not e.bound().contains(0):return 'bias'
        if split and not e.g[3].contains(0):
            weights=list(e.g);weights[3]=arb(0)
            root=-Form(e.c,weights).bound()/e.g[3]
            if root<0 or root>0:
                # Discard one half only if zero is strictly outside it.
                return test(fs,tag,(S,D,H,(2*K[0]+int(root>0),K[1]+1)),controls,False)
        if not controls:
            (pen,gap,axis),(pe2,ga2,ax2)=pair(1)
            if (pen+pe2).restrict(e)<0:return 'penalty'
            if any((gap+ga2-v).restrict(e)>0 for v in (axis,ax2)):return 'axis'
        l,r=pair(3)
        A,B,C=[x[0]+y[0] for x,y in zip(l,r)]
        if A.restrict(e)<0 or C.restrict(e)<0:return 'negative'
        if not (A*C-B*B).restrict(e).contains(0):return 'det'
        y0=divide(-B.c.mid(),C.c.mid())
        f=A+(B*2+C*y0)*y0;cross=B+C*y0
        if f.restrict(e)<0:return 'negative-fold'
        if not (C*f-cross*cross).restrict(e).contains(0):return 'centered-det'
        y=y0-divide(cross.restrict(e),C.restrict(e))
        (u1,j1),(u2,j2)=pair(2)
        d0=coord(*D);k0=coord(*K)
        dh=(u1-j1*y).restrict(e);weak=(j2*y-u2).restrict(e)
        dk=k0-divide(weak,d0) if tag=='common' else divide(weak-d0*k0,1-d0)
        def cubic(row,vel,depth):
            return sum(y**i*(-d0*2**(D[1]+1)*v[0]+vel*2**(depth+1)*v[1])*c for i,((_,v),c) in enumerate(zip(row,(1,2,1))))
        if not (cubic(l,dh,H[1])+cubic(r,dk,K[1])).contains(0):return 'cubic'
        return 'retain'
    except Wide:return 'wide'
    except ValueError as err:
        if str(err)!='signal':raise
        return 'signal'
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('scalar-forms'):fs={'strong':prepare('strong')}
    for tag in ['mixed','common']:
        with stage('implicit-chart',chart=tag):
            fs[tag]=prepare(tag)
            controls(fs,tag,test)
            src=ROOT_OUT/f'ordinary-cubic-grid-{tag}-1.json'
            paths=[p for p in json.loads(src.read_text())['pending'] if tag=='common' or address(p)[0]>=16]
            limit=int(sys.argv[1]);sample=paths[::max(1,len(paths)//limit)][:limit]
            out=ROOT_OUT/f'implicit-{tag}-{sys.argv[2]}.json';assert not out.exists()
            rows={}
            def save():
                counts=dict(Counter(rows.values()))
                emit('joint-progress',chart=tag,completed=len(rows),total=len(sample),counts=counts)
                tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,counts=counts,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),parent=hashlib.sha256(src.read_bytes()).hexdigest())));os.replace(tmp,out)
            for p in sample:
                box=tuple((i,5) for i in address(p))
                rows[p]=test(fs,tag,box)
                if len(rows)%100==0:save()
            save();print(tag,Counter(rows.values()),flush=True)
