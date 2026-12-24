"""Compare the two scalar blocks without dividing by either signal."""
from ordinary_implicit_chart import *
from singular_band_search import roots,box
from ordinary_common_square import fourth
from replay_affine_exact_cover import accounting
from time import monotonic
def families(tag):
    D,N,P,Z,A,B,C,pen,gap,axis,U,J=polys(tag)
    # Rescale both physical blocks by the same inverse 12*d²*q.
    unit0=sp.Poly(12*d*d*q,s,d,h,domain=sp.ZZ)
    groups=[[N,D],[N*unit0,P,pen,gap,axis],[N*Z*unit0,A,B,C],[Z,U,J]]
    for idx,group in enumerate(groups):
        gcd0=group[0]
        for p in group[1:]:gcd0=gcd0.gcd(p)
        for t in (s,d,h,1-s,1-d,1-h):
            f=sp.Poly(t,s,d,h,domain=sp.ZZ)
            while gcd0.rem(f).is_zero:
                gcd0=gcd0.exquo(f);group=[p.exquo(f) for p in group]
        groups[idx]=group
    return groups
def jet(tag):
    groups=families(tag)
    @lru_cache(maxsize=64)
    def pack(j,depths):
        def offset(e):return sum(i*k for i,k in zip(e,depths))
        u=max(offset(e) for p in groups[j] for e,c in p.terms())
        return [ring.from_dict({e:int(c)<<(u-offset(e)) for e,c in p.terms()}) for p in groups[j]]
    @lru_cache(maxsize=12000)
    def get(j,coords):
        shift=[x+2*i+1 for x,(i,r) in zip(xyz,coords)]
        depths=tuple(r+1 for i,r in coords)
        den,*nums=[p.compose(*shift) for p in pack(j,depths)]
        if not span(den)>0:raise Wide
        return [rational(p,den,tag=='strong',j==2) for p in nums]
    return get
def test_box(fs,tag,coords,controls=False,shrink=True):
    S,D,H,K=coords
    def pair(j):return fs['strong'](j,(S,D,H)),fs[tag](j,(S,D,K))
    try:
        (u,),(v0,)=pair(0);e=u-v0
        if not e.bound().contains(0):return 'bias'
        if shrink and not e.g[3].contains(0):
            bound=-Form(e.c,[*e.g[:3],0]).bound()/e.g[3]
            if bound>0 or bound<0:
                return test_box(fs,tag,(S,D,H,(2*K[0]+int(bound>0),K[1]+1)),controls,False)
        (p,pen,gap,v1),(r,pen2,gap2,v2)=pair(1)
        P=p.restrict(e);R0=r.restrict(e)
        if P<0 or R0<0:return 'signal'
        def comb(l,w):return l*r+w*p
        if not controls:
            if comb(pen,pen2).restrict(e)<0:return 'penalty'
            if any(t.restrict(e)>0 for t in (comb(gap-v1,gap2),comb(gap,gap2-v2))):return 'axis'
        left,right=pair(2)
        A,B,C=[comb(l[0],w[0]) for l,w in zip(left,right)]
        if A.restrict(e)<0 or C.restrict(e)<0:return 'negative'
        if not (A*C-B*B).restrict(e).contains(0):return 'det'
        y0=divide(-B.c.mid(),C.c.mid())
        cross=B+C*y0;angle=A+(B+cross)*y0
        if angle.restrict(e)<0:return 'negative-fold'
        if not (angle*C-cross*cross).restrict(e).contains(0):return 'centered-det'
        y=y0-divide(cross.restrict(e),C.restrict(e))
        (u,j),(w,b0)=pair(3)
        dh=(u-j*y).restrict(e);db=(b0*y-w).restrict(e)
        dx=coord(*D);k0=coord(*K)
        dk=k0-divide(db,dx) if tag=='common' else divide(db-dx*k0,1-dx)
        # Differentiate the normalized blocks with frozen weights at a kernel.
        def derive(row,velocity,dep):
            return sum(f*(-dx*2**(D[1]+1)*a+velocity*2**(dep+1)*b) for f,(_, (a,b)) in zip((1,2*y,y*y),row))
        if not (R0*derive(left,dh,H[1])+P*derive(right,dk,K[1])).contains(0):return 'cubic'
        return 'retain'
    except Wide:return 'wide'
def search(tag,lo,hi,depth,budget,name):
    target=ROOT_OUT/f'cross-{name}.json';assert not target.exists()
    with stage('derive-and-control',chart=tag):
        todo,sha=roots(tag,lo,hi)
        fs={t:jet(t) for t in ('strong',tag)}
        controls(fs,tag,test_box)
    done=0;n=0;rows={};pending=[];queue=[];last=monotonic()
    if len(sys.argv)>7:
        prev=json.loads((ROOT_OUT/f'cross-{sys.argv[7]}.json').read_text())
        assert (prev['tag'],prev['lo'],prev['hi'],prev['roots'],prev['parent'])==(tag,lo,hi,todo,sha)
        done=prev['done'];rows=prev['rows'];pending=prev['pending'];queue=prev['queue']
        assert done<=len(todo) and not pending
        emit('resume',previous=sys.argv[7],roots_done=done,queued=len(queue),leaves=len(rows))
    def save():
        summary=dict(chart=tag,completed=done,total=len(todo),visited=n,open=len(pending),queue=len(queue),counts=dict(Counter(rows.values())))
        emit('cross-progress',**summary)
        tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(dict(tag=tag,lo=lo,hi=hi,depth=depth,roots=todo,done=done,rows=rows,pending=pending,queue=queue,parent=sha,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,target);return summary
    with stage('signal-free',chart=tag,lo=lo,hi=hi,max_depth=depth,budget=budget):
        save()
        for root in todo[done:]:
            if not queue:queue=[root]
            while queue and n<budget:
                p=queue.pop();n+=1;coords=box(p)
                why=test_box(fs,tag,coords)
                if why in ('wide','retain') and tag=='common' and len(p)>28 and coords[1][0]*8>=7*2**coords[1][1]:
                    z=fourth(coords)
                    if not isinstance(z,str) and z<0:why='quartic'
                if why not in ('wide','retain'):rows[p]=why
                elif len(p)>=depth:pending.append(p)
                else:queue.extend((p+'1',p+'0'))
                if n%500==0 or monotonic()-last>=6:save();last=monotonic()
            if queue:break
            done+=1
        print(json.dumps(save()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search(sys.argv[1],*map(int,sys.argv[2:6]),sys.argv[6])
