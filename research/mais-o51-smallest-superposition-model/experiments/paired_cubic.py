"""Correlated scalar directional derivatives, with frozen physical weights."""
from signal_free_search import *
from itertools import combinations

def affine_gradient(p,q0,strong,derivs):
    v=rational(p,q0,strong,False)
    if not derivs:return v
    b=q0[zero];a=p[zero];den=span(q0)
    grad=[b*p[key]-a*q0[key] for key in keys]
    rem=p*(b*b)-q0*(a*b+sum(t*x for t,x in zip(grad,xyz)))
    err=span(rem)/den
    def partial(i):
        t=rem.derivative(i)
        lin=[t[key] for key in keys]
        L=sum(x*y for x,y in zip(lin,xyz))
        rest=span(t-L)-span(L)*span(q0-b)/b-err*span(q0.derivative(i))
        g=[arb(z)/(b**3) for z in lin]
        g.insert(3 if strong else 2,0)
        return Form((arb(grad[i])+rest/den)/(b*b),g)
    return v,(partial(1),partial(2))

def build(tag):
    groups=families(tag)
    @lru_cache(maxsize=64)
    def pack(j,depths):
        def offset(e):return sum(i*k for i,k in zip(e,depths))
        u=max(offset(e) for p in groups[j] for e,c in p.terms())
        return [ring.from_dict({e:int(c)<<(u-offset(e)) for e,c in p.terms()}) for p in groups[j]]
    @lru_cache(maxsize=6000)
    def get(j,coords):
        shift=[x+2*i+1 for x,(i,r) in zip(xyz,coords)]
        depths=tuple(r+1 for i,r in coords)
        den,*nums=[p.compose(*shift) for p in pack(j,depths)]
        if not span(den)>0:raise Wide
        return [affine_gradient(p,den,tag=='strong',j==2) for p in nums]
    return get

def quotient(u,v):
    m=v.c.mid();c=divide(u.c.mid(),m);w=u-v*c
    return w*(1/m)+c+divide(w.bound()*(m-v.bound()),m*v.bound())

def coordinate(axis,i):
    a,n=axis
    return Form(arb((2*a+1,-n-1)),[arb((int(j==i),-n-1)) for j in range(4)])

def separated(f,e,t):
    if not f.restrict(e).contains(0):return True
    for i,j in combinations(range(4),2):
        det=e.g[i]*t.g[j]-e.g[j]*t.g[i]
        if det.contains(0):continue
        a=((f.g[i]*t.g[j]-f.g[j]*t.g[i])/det).mid()
        b=((e.g[i]*f.g[j]-e.g[j]*f.g[i])/det).mid()
        if not (f-e*a-t*b).bound().contains(0):return True
    return False

def paired(fs,tag,coords,controls=False):
    S,D,H,K=coords
    def pair(j):return fs['strong'](j,(S,D,H)),fs[tag](j,(S,D,K))
    try:
        (u,),(v0,)=pair(0);e=u-v0
        if not e.bound().contains(0):return 'bias'
        (p,pen,gap,v1),(r,pen2,gap2,v2)=pair(1)
        left,right=pair(2)
        A,B,C=[l[0]*r+w[0]*p for l,w in zip(left,right)]
        det=A*C-B*B
        if not det.restrict(e).contains(0):return 'det'
        if not controls:
            for name,f in [('penalty',pen*r+pen2*p),('axis',(v1-gap)*r-gap2*p),('axis',(v2-gap2)*p-gap*r)]:
                if f.restrict(e)<0:return name
        y=quotient(-B,C)
        (u,j),(w,b0)=pair(3)
        dx=coordinate(D,1);k0=coordinate(K,3)
        dh=u-j*y;db=b0*y-w
        dk=k0-quotient(db,dx) if tag=='common' else quotient(db-dx*k0,1-dx)
        def change(entry,vel,dep):
            a,b=entry[1]
            return vel*b*2**(dep+1)-dx*a*2**(D[1]+1)
        # Pair same powers before multiplication by the common kernel slope.
        c=[change(l,dh,H[1])*r+change(w,dk,K[1])*p for l,w in zip(left,right)]
        f=c[0]+y*(c[1]*2+y*c[2])
        return 'paired' if separated(f,e,det) else 'retain'
    except Wide:return 'wide'

def search(name,depth,budget):
    src=ROOT_OUT/'cross-c910.json'
    data=json.loads(src.read_text())
    todo=data['pending'] if name.startswith('pilot') else data['pending']+data['queue']+data['roots'][data['done']+bool(data['queue']):]
    assert len(data['pending'])==154 and len(todo) in (154,538)
    out=ROOT_OUT/f'paired-{name}.json';assert not out.exists()
    with stage('prepare-and-control'):
        fs={t:build(t) for t in ('strong','common','mixed')}
        for tag in ('common','mixed'):controls(fs,tag,paired)
        cheap={t:jet(t) for t in ('strong','common')}
    rows={};pending=[];queue=[];done=n=0;last=monotonic()
    def save():
        state=dict(completed=done,total=len(todo),visited=n,open=len(pending),queue_size=len(queue),counts=dict(Counter(rows.values())))
        emit('paired-progress',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,roots=todo,rows=rows,pending=pending,queue=queue,parent=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out)
        return state
    with stage('paired-cover',depth=depth,budget=budget):
        for root in todo:
            queue=[root]
            while queue and n<budget:
                p=queue.pop();n+=1;axes=box(p)
                why=test_box(cheap,'common',axes) if len(p)<36 else 'retain'
                if why in ('wide','retain') and len(p)>=26:why=paired(fs,'common',axes)
                if why not in ('wide','retain'):rows[p]=why
                elif len(p)>=depth:pending.append(p)
                else:queue.extend((p+'1',p+'0'))
                if n%250==0 or monotonic()-last>5:save();last=monotonic()
            if queue:break
            done+=1
            if done==154:save()
        print(json.dumps(save()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
