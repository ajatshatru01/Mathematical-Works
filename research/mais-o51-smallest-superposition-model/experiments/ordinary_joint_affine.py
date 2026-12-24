"""Correlated first-order enclosures of the physical stationary tests."""
from ordinary_tensor import *
from audit_interior_radial import normalized
from fractions import Fraction
ctx.prec=128
unit=arb(0,1)
class Form:
    def __init__(self,c,g=(0,0,0,0)):
        self.c=arb(c);self.g=tuple(map(arb,g))
    def __add__(self,y):
        if not isinstance(y,Form):return Form(self.c+y,self.g)
        return Form(self.c+y.c,[u+v for u,v in zip(self.g,y.g)])
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def dev(self):return sum(abs(t) for t in self.g)*unit
    def bound(self):return self.c+self.dev()
    def __mul__(self,y):
        if not isinstance(y,Form):return Form(self.c*y,[u*y for u in self.g])
        return Form(self.c*y.c+self.dev()*y.dev(),[u*y.c+v*self.c for u,v in zip(self.g,y.g)])
    __rmul__=__mul__
    def restrict(self,e):
        # On e=0 every linear combination has the same value.
        out=self.bound()
        for i in (3,2,1,0):
            if not e.g[i].contains(0):
                a=(self.g[i]/e.g[i]).mid()
                z=(self-e*a).bound()
                out=out.intersection(z) if out.overlaps(z) else out.union(z)
        return out
def polys(tag):
    M,X,D,XX,Xb,H,B,Y,N,YY,Yb,G=normalized(tag)
    Z=N*H-D*G;P=(D*Y-N*X)*(1 if tag=='strong' else -1)
    U=N*Xb-D*Yb;J=D*N
    base=sp.Poly(8*d*d*q,s,d,h);axis=sp.Poly(24*d*d*v,s,d,h)
    return [D,N,P,Z,(N*XX-D*YY)*Z-U*U,-D*Y*Z+U*J,D*B*Z-J*J,
            D*B-2*N*M,D*base-N*B,D*axis,U,J]
def taylor(polynomials):
    deg=tuple(map(int,map(max,zip(*(p.degree_list() for p in polynomials)))))
    t=np.zeros(tuple(n+1 for n in deg)+(len(polynomials),),dtype=object)
    for i,p in enumerate(polynomials):
        for e,c in p.terms():t[e+(i,)]=int(c)
    @lru_cache(maxsize=1024)
    def shift(n,k,r):
        m=2*k+1
        return np.array([[comb(j,i)*m**(j-i)*2**((r+1)*(n-j)) if j>=i else 0 for j in range(n+1)] for i in range(n+1)],dtype=object)
    @lru_cache(maxsize=48)
    def partial(axes):
        if not axes:return t
        i=len(axes)-1
        return np.moveaxis(np.tensordot(shift(deg[i],*axes[-1]),partial(axes[:-1]),axes=(1,i)),0,i)
    @lru_cache(maxsize=4096)
    def compute(axes,strong):
        z=partial(axes);scale=sum((r+1)*n for (k,r),n in zip(axes,deg))
        c=z[0,0,0];g=[z[1,0,0],z[0,1,0],z[0,0,1]]
        err=abs(z).sum(axis=(0,1,2))-abs(c)-sum(abs(x) for x in g)
        assert min(err)>=0
        g.insert(3 if strong else 2,[0]*len(c))
        return [Form(arb((u,-scale),(r,-scale)),[arb((x,-scale)) for x in row]) for u,r,row in zip(c,err,zip(*g))]
    return compute
def check_box(fs,tag,box,controls=False):
    S,D,H,K=box
    l=fs['strong']((S,D,H),True);r=fs[tag]((S,D,K),False)
    h1,j,p,z,a1,b1,c1,pen1,g1,v1,u1,t1=l
    h2,n,r0,g,a2,b2,c2,pen2,g2,v2,u2,t2=r
    e=h1*n-h2*j
    if not e.bound().contains(0):return 'bias'
    for f in (p,r0,z,g):
        if f.restrict(e)<0:return 'signal'
    if not controls:
        # Equal T permits using each scalar bias equation. Divide by each P_i/N_i.
        if (pen1*r0+pen2*p).restrict(e)<0:return 'penalty'
        # gap_i = 8d²q*T-B_i. Multiply by N_i and divide by P_i.
        gap=g1*r0+g2*p
        for axis in (v1*r0,v2*p):
            if (gap-axis).restrict(e)>0:return 'axis'
    left=g*r0;right=z*p
    A=a1*left+a2*right;B=b1*left+b2*right;C=c1*left+c2*right
    if A.restrict(e)<0 or C.restrict(e)<0:return 'negative'
    if not (A*C-B*B).restrict(e).contains(0):return 'det'
    if not C.c.contains(0):
        y=(-B.c/C.c).mid()
        b0=B+C*y;f=A+(B*2+C*y)*y
        if f.restrict(e)<0:return 'negative-fold'
        if not (f*C-b0*b0).restrict(e).contains(0):return 'centered-det'
    return 'retain'
def controls(fs,tag,check_box=check_box):
    for name in ['interior-cusp-examples-v1','common-positive-cusps-v1']:
        for row in json.loads((ROOT/f'certificates/{name}.json').read_text())['rows']:
            if (row['code']=='++--')!=(tag=='mixed'):continue
            x,t,y,z=[Fraction(a)*b for a,b in zip(row['center'][:4],row['factors'])]
            point=[Fraction(row['S']),x,y,z/x if tag=='common' else (1-z)/(1-x)]
            box=tuple((int(a*2**18),18) for a in point)
            assert check_box(fs,tag,box,True)=='retain'
            result=check_box(fs,tag,box)
            emit('control',chart=tag,sparsity=row['S'],result=result)
            assert result in ('penalty','axis')
def main():
    with stage('strong-jet'):fs={'strong':taylor(polys('strong'))}
    for tag in ['mixed','common']:
        with stage('chart-jet',chart=tag):
            fs[tag]=taylor(polys(tag));controls(fs,tag)
        with stage('joint-test',chart=tag):
            src=ROOT_OUT/f'ordinary-cubic-grid-{tag}-1.json'
            paths=json.loads(src.read_text())['pending']
            paths=[p for p in paths if tag=='common' or address(p)[0]>=16]
            limit=int(sys.argv[1]);sample=paths[::max(1,len(paths)//limit)][:limit]
            out=ROOT_OUT/f'joint-affine-{tag}-{sys.argv[2]}.json';assert not out.exists()
            rows={}
            def save():
                counts=dict(Counter(rows.values()))
                emit('joint-progress',chart=tag,completed=len(rows),total=len(sample),counts=counts)
                tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,counts=counts,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),parent=hashlib.sha256(src.read_bytes()).hexdigest())));os.replace(tmp,out)
            for p in sample:
                box=tuple((i,5) for i in address(p))
                rows[p]=check_box(fs,tag,box)
                if len(rows)%100==0:save()
            save();print(tag,Counter(rows.values()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    main()
