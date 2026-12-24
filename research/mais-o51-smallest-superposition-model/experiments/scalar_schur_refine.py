"""Use each component's own bias equation for the two normalized Schur blocks."""
from interior_bernstein_jets import *
from math import lcm
from pathlib import Path
from functools import lru_cache
from integer_bernstein_cover import packed,packed_halves
def expressions(tag):
    strong=tag=='strong';sig=1 if strong else -1
    x=1/d if strong else d;beta=1-h if strong else (1-d*h if tag=='common' else (1-d)*h)
    m=chamber_moment(s,a,-1,b,'++--' if tag=='mixed' else '++-+')
    def poly(z):return sp.Poly(sp.cancel(12*d**2*z.subs({a:x,b:beta})),s,d,h,domain=sp.ZZ)
    def row(z):
        dx=sig*a*z.diff(a)
        return [poly(t) for t in (z,dx,z.diff(b),sig*a*dx.diff(a),dx.diff(b),z.diff(b,2))]
    M,X,D,XX,Xb,H=row(m);B,Y,N,YY,Yb,G=row(m.diff(a))
    Z=N*H-D*G;P=sig*(D*Y-N*X);U=N*Xb-D*Yb;J=D*N
    ps=[Z*P,(N*XX-D*YY)*Z-U*U,-D*Y*Z+U*J,D*B*Z-J*J]
    fac=ps[0]
    for p in ps[1:]:fac=fac.gcd(p)
    for x in (s,d,h,1-s,1-d,1-h):
        z=sp.Poly(x,s,d,h,domain=sp.ZZ)
        while fac.rem(z).is_zero:
            ps=[p.exquo(z) for p in ps];fac=fac.exquo(z)
    return ps
def setup(tag):
    ps=expressions(tag);deg=tuple(map(max,zip(*(z.degree_list() for z in ps))))
    coeff=[coefficients(p,[(0,1)]*3,with_scale=True,degrees=deg) for p in ps]
    den=lcm(*(int(n) for _,n in coeff))
    table=np.stack([v*(den//int(n)) for v,n in coeff],axis=3)
    emit('schur-table',chart=tag,degrees=list(map(int,deg)))
    arr=packed(table)
    @lru_cache(maxsize=80)
    def restrict(path):
        if not path:return arr
        return packed_halves(restrict(path[:-1]),path[-1][0])[path[-1][1]]
    @lru_cache(maxsize=50000)
    def bounds(path):
        lo,hi=restrict(path)
        bot=lo.reshape(-1,4).min(axis=0);top=hi.reshape(-1,4).max(axis=0)
        return tuple(arb(int(x)).union(arb(int(y))) for x,y in zip(bot,top))
    return bounds
def project(path,idx):
    return tuple((min(axis,2),int(bit)) for i,bit in enumerate(path) if (axis:=(1,0,2,3)[i%4])<2 or axis==idx)
def why(left,right):
    p,a,b,c=left;r,x,y,z=right
    if p<0 or r<0:return 'signal'
    A=a*r+x*p;B=b*r+y*p;C=c*r+z*p
    if A<0 or C<0:return 'negative'
    if not (A*C-B*B).contains(0):return 'nonsingular'
    if A>0 or C>0:return 'rank-one-only'
    if not B.contains(0):return 'rank-one-only'
    return 'unresolved'
def run(tag,fs):
    src=ROOT/f'experiments/output/coupled-{tag}-20.json'
    data=json.loads(src.read_text());assert not data['frontier']
    out=ROOT/f'experiments/output/refined-schur-{tag}-20.json';assert not out.exists()
    paths=[p for p,r in data['rows'].items() if not r.startswith('poly:')]
    results={}
    def save():
        counts=Counter(results.values())
        emit('refine',chart=tag,completed=len(results),total=len(paths),counts=dict(counts))
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(parent=hashlib.sha256(src.read_bytes()).hexdigest(),total=len(paths),results=results,counts=counts)))
        os.replace(tmp,out)
    for p in paths:
        results[p]=why(fs['strong'](project(p,2)),fs[tag](project(p,3)))
        if len(results)%1000==0:save()
    save();print(tag,Counter(results.values()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('strong-block'):fs={'strong':setup('strong')}
    for tag in sys.argv[1:] or ('mixed','common'):
        with stage('refine-schur',chart=tag):
            fs[tag]=setup(tag);run(tag,fs)
