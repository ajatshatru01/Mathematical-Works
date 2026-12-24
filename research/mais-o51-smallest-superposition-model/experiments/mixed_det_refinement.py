"""Refine determinant straddlers with bias and global tests on the same cells."""
from singular_tensor_band import *
from mixed_joint_strip import normalized,global_tests,coefficients,positive,sep,halves
from functools import lru_cache
def children(raw,j,mode):
    if mode=='search':return downward(raw,j)
    z=np.moveaxis(raw,j,0)
    a=np.empty_like(z);b=np.empty_like(z)
    # Upper control net obtained by averaging with upward rounding.
    for k in range(len(z)):
        a[k]=z[0];b[len(z)-1-k]=z[-1]
        z=(z[:-1]+z[1:]+1)//2
    return np.moveaxis(a,0,j),np.moveaxis(b,0,j)
def descend(pre,p):
    assert all(v.startswith(u) for u,v in zip(pre,bits(p)))
    return [(j,int(v)) for i,v in enumerate(p) if i//4>=len(pre[(j:=(1,0,2,3)[i%4])])]
def run(name,limit,depth,resume=False):
    path=ROOT_OUT/f'singular-mixed-{name}.json'
    base=ROOT_OUT/f'band-det-mixed-{name}.json'
    inp=json.loads(path.read_text());part=json.loads(base.read_text())
    todo=[inp['pending'][i] for i in part['pending']]
    output=ROOT_OUT/f'mixed-refine-{name}.json'
    previous={}
    if resume:
        previous=json.loads(output.read_text())
        assert not previous['queue'] and previous['done']==len(todo)
        todo=previous['pending']
        output=ROOT_OUT/f'mixed-refine-{name}-continued.json'
    assert not output.exists() and todo
    with stage('local-exact-net'):
        pre=stem(todo)
        terms=independent_det('mixed')
        det,err,scale=makegrid(terms,pre)
        ps=global_tests(normalized('strong'),normalized('mixed'))
        signed={k:(-ps[k] if k=='penalty' else ps[k]) for k in ('E','penalty','gap1','gap2')}
        deg=tuple(map(max,zip(*(v.degree_list() for v in signed.values()))))
        tt={k:coefficients(v,domain(pre),degrees=deg) for k,v in signed.items()}
    n=0;done=0;rows=previous.get('rows',{});pending=[];queue=[];last=monotonic()
    def save():
        counts=Counter(v[0] for v in rows.values())
        emit('mixed-refinement',visited=n,completed=done,total=len(todo),counts=dict(counts),open=len(pending),queued=len(queue))
        tmp=output.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(rows=rows,pending=pending,queue=queue,roots=todo,done=done,counts=counts,prefix=pre,scale=str(scale),parent=hashlib.sha256(base.read_bytes()).hexdigest())))
        os.replace(tmp,output)
    @lru_cache(maxsize=42)
    def restrict(seq):
        if not seq:return det,err,tt
        z,e,t=restrict(seq[:-1]);j,b=seq[-1]
        return downward(z,j)[b],e+z.shape[j]-1,{k:halves(x,j)[b] for k,x in t.items()}
    def reason(p):
        z,e,t=restrict(tuple(descend(pre,p)))
        if z.min()>0:return ('positive',)
        if z.max() < -e:return ('negative',)
        ends=[(i,i+1,1<<r) for i,r in box(p)]
        if positive(t['E'],ends) or positive(-t['E'],ends):return ('E',)
        for k in ('penalty','gap1','gap2'):
            a=t[k]
            if positive(a,ends) or (k=='penalty' and a.min()>=0):return (k,'0')
            u=sep(a,t['E'])
            if u is not None:return (k,u)
    with stage('refine',total=len(todo),budget=limit,max_depth=depth):
        for root in todo:
            queue=[root]
            while queue and n<limit:
                p=queue.pop();n+=1;v=reason(p)
                if v:rows[p]=v
                elif len(p)>=depth:pending.append(p)
                else:queue.extend((p+'1',p+'0'))
                if n%100==0 or monotonic()-last>6:save();last=monotonic()
            if queue:break
            done+=1
        save()
        print(json.dumps(dict(visited=n,done=done,total=len(todo),pending=len(pending),counts=Counter(v[0] for v in rows.values()))))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),'--resume' in sys.argv)
