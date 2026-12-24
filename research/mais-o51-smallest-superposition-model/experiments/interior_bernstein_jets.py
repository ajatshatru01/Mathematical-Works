"""Sharper coupled bounds using exact scalar moment tensors and dyadic restriction."""
import interior_kernel_cover as base
from interior_kernel_cover import *
from integer_bernstein_cover import coefficients,halves
from functools import lru_cache
import numpy as np
def tables(tag):
    m=chamber_moment(s,a,-1,b,'++--' if tag=='mixed' else '++-+')
    strong=tag=='strong'
    sub={a:1/d,b:1-h} if strong else {a:d,b:1-d*h if tag=='common' else (1-d)*h}
    seq=[]
    for z in [m,m.diff(a)]:
        for i in range(5):
            for j in range(5-i):
                val=sp.cancel(12*d*d*(z.diff(b,j).subs(sub)))
                seq.append(sp.Poly(val,s,d,h))
            z=sp.cancel((1 if strong else -1)*a*z.diff(a))
    deg=tuple(map(max,zip(*(p.degree_list() for p in seq))))
    tables=[coefficients(p,[(0,1)]*3,with_scale=True,degrees=deg) for p in seq]
    from math import lcm
    scale=lcm(*(int(den) for _,den in tables))
    arr=np.stack([v*(scale//int(den)) for v,den in tables],axis=3)
    emit('root-jet-table',chart=tag,degrees=list(map(int,deg)))
    return arr,scale
indices=[(i,j) for i in range(5) for j in range(5-i)]
def make(tag):
    arr,scale=tables(tag)
    @lru_cache(maxsize=96)
    def restrict(path):
        if not path:return arr,scale
        prev,den=restrict(path[:-1]);axis,bit=path[-1]
        return halves(prev,axis)[bit],den*2**(prev.shape[axis]-1)
    @lru_cache(maxsize=12000)
    def bounds(path):
        a,den=restrict(path)
        flat=a.reshape(-1,30);low=flat.min(axis=0);high=flat.max(axis=0)
        vals=[arb(int(x)).union(arb(int(y)))/den for x,y in zip(low,high)]
        return dict(zip(indices,vals)),dict(zip(indices,vals[15:]))
    return bounds
def test(tag,jets,paths,box):
    S,D,H,K=box
    p=jets['strong'](paths[0]);r=jets[tag](paths[1])
    # The derivative tables have a common positive d^2 multiplier.
    # Normalize only after intersection. Zero-face boxes use the exact bias test.
    M,N=p;P,Q=r
    e=M[0,1]*Q[0,1]-P[0,1]*N[0,1]
    if not e.contains(0):return 'exclude-bias-cross'
    return base.coupled(S,p,r,D*D)
def visit(tag,jets,depth,out):
    start=monotonic();stack=[('',[(0,0)]*4,((),()))];rows={};n=0
    def checkpoint():
        counts=Counter(rows.values())
        emit('cover-progress',chart=tag,visited=n,leaves=len(rows),queued=len(stack),counts=dict(counts),elapsed_chart=monotonic()-start)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(chart=tag,depth=depth,visited=n,rows=rows,stack=stack,counts=counts,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out)
    while stack:
        path,bounds,paths=stack.pop();n+=1
        box=[arb((2*i+1,-j-1),(1,-j-1)) for i,j in bounds]
        why=test(tag,jets,paths,box)
        if why.startswith('exclude-') or len(path)==depth:rows[path]=why
        else:
            axis=(1,0,2,3)[len(path)%4];i,j=bounds[axis]
            for bit in (1,0):
                child=list(bounds);child[axis]=(2*i+bit,j+1)
                pp=tuple(p+((min(axis,2),bit),) if axis<2 or axis==idx+2 else p for idx,p in enumerate(paths))
                stack.append((path+str(bit),child,pp))
        if n%1000==0:checkpoint()
    checkpoint();print(tag,n,Counter(rows.values()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('strong-jet'):jets={'strong':make('strong')}
    for tag in ['mixed','common']:
        with stage('full-box-partition',chart=tag):
            jets[tag]=make(tag)
            out=ROOT/f'experiments/output/interior-bernstein-{tag}-{sys.argv[1]}.json';assert not out.exists()
            visit(tag,jets,int(sys.argv[1]),out)
