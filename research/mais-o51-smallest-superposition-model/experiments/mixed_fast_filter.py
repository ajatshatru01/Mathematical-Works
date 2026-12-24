"""Integer lower/upper prefilter. No rejection relies on a floating separator proposal."""
from singular_tensor_band import *
from integer_bernstein_cover import packed_halves
def fast(a,b):
    # Strict positivity in fixed-point arithmetic. A and B are lower/upper pairs.
    if a[0].min()>0:return '0'
    for i in (1,0):
        l=a[0];r=b[i]
        if i==1:r=-r
        pos=r>0;neg=r<0
        if not pos.any() or not neg.any() or ((r==0)&(l<=0)).any():continue
        lo=max(0.,(-l[pos]/r[pos]).max());hi=(-l[neg]/r[neg]).min()
        if not hi>lo:continue
        # Strict interval bounds on every product. No speculative integer overflow.
        peak=max(int(abs(l).max()),int(abs(r).max()),1)
        mx=(2**61-1)//peak
        if mx<2:continue
        c=Q(float((lo+hi)/2)).limit_denominator(min(1<<22,mx))
        if c.numerator>mx or c.denominator>mx:continue
        if (l*c.denominator+r*c.numerator).min()>0:return str(-c if i else c)
def run(name,budget,depth,suffix):
    src=ROOT_OUT/f'singular-mixed-{name}.json'
    data=json.loads(src.read_text());input0=ROOT_OUT/f'band-det-mixed-{name}.json'
    panel=json.loads(input0.read_text())
    todo=sorted(data['pending'][i] for i in panel['pending'])
    dest=ROOT_OUT/f'mixed-fast-{suffix}.json';assert not dest.exists()
    with stage('fast-prepare',total=len(todo)):
        pre=stem(todo);terms=independent_det('mixed');det,err,ds=makegrid(terms,pre)
        raw=global_tests(normalized('strong'),normalized('mixed'))
        polys={'E':raw['E'],'gap1':raw['gap1'],'penalty':-raw['penalty'],'gap2':raw['gap2']}
        deg=tuple(map(max,zip(*(v.degree_list() for v in polys.values()))))
        tables={};scales={}
        for k,v in polys.items():
            a=coefficients(v,domain(pre),degrees=deg)
            b=max(1,int(abs(a).max())//(1<<39)+1)
            scales[k]=b
            tables[k]=(np.array(a//b,dtype=np.int64),np.array(-((-a)//b),dtype=np.int64))
    @lru_cache(maxsize=42)
    def net(seq):
        if not seq:return tables
        j,b=seq[-1]
        return {k:packed_halves(v,j)[b] for k,v in net(seq[:-1]).items()}
    @lru_cache(maxsize=42)
    def determinant(seq):
        if not seq:return det,err
        j,b=seq[-1];z,e=determinant(seq[:-1])
        return downward(z,j)[b],e+z.shape[j]-1
    def test(p):
        seq=tuple((j,int(v)) for i,v in enumerate(p) if i//4>=len(pre[(j:=(1,0,2,3)[i%4])]))
        t=net(seq);e=t['E']
        if e[0].min()>0 or e[1].max()<0:return ['E']
        for k in ('gap1','penalty','gap2'):
            c=fast(t[k],e)
            if c is not None:return [k,str(Q(c)*scales[k]/scales['E'])]
        z,r=determinant(seq)
        if z.min()>0:return ['positive']
        if z.max() < -r:return ['negative']
    rows={};pending=[];queue=[];done=n=0;last=monotonic()
    def save():
        counts=Counter(v[0] for v in rows.values());stats=dict(visited=n,completed=done,total=len(todo),pending=len(pending),queued=len(queue),counts=counts)
        emit('fast-progress',**stats)
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,pending=pending,queue=queue,roots=todo,done=done,prefix=pre,counts=counts,parent=hashlib.sha256(input0.read_bytes()).hexdigest())))
        os.replace(tmp,dest);return stats
    with stage('fast-cover',total=len(todo),depth=depth,budget=budget):
        save()
        for root in todo:
            queue=[root]
            while queue and n<budget:
                p=queue.pop();n+=1;why=test(p)
                if why:rows[p]=why
                elif len(p)>=depth:pending.append(p)
                else:queue.extend((p+'1',p+'0'))
                if n%500==0 or monotonic()-last>8:save();last=monotonic()
            if queue:break
            done+=1
        print(json.dumps(save()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
