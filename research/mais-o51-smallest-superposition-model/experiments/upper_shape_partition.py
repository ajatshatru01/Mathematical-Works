"""Entire high-S partition. Audit inherited exclusions and use exact E separators."""
from singular_tensor_band import *
from audit_interior_radial import normalized,global_tests,positive
from mixed_fast_filter import fast
from integer_bernstein_cover import packed_halves
import platform

def run(tag,lo,name):
    path=ROOT_OUT/f'coupled-{tag}-20.json'
    data=json.loads(path.read_text());assert not data['frontier']
    rows=data['rows']
    def partition(ps):accounting([dict(path=p) for p in ps],[])
    partition(rows)
    try:partition(list(rows)[1:])
    except AssertionError:pass
    else:raise AssertionError('missing leaf accepted')
    outside=[p for p in rows if not active(p,lo,32)]
    todo={p:r for p,r in rows.items() if active(p,lo,32)}
    out=ROOT_OUT/f'upper-{name}.json';assert not out.exists()
    checked={};pending=[]
    def save():
        state=dict(chart=tag,total=len(todo),completed=len(checked)+len(pending),open=len(pending),counts=Counter(r[0] for r in checked.values()))
        emit('shape-cover',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,rows=checked,pending=pending,outside=outside,lo=lo,hi=32,parent=hashlib.sha256(path.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out)
        return state
    with stage('shape-polynomials',chart=tag,lo=lo,total=len(todo)):
        ps=global_tests(normalized('strong'),normalized(tag))
        for k in ('P','R','penalty','swap'):ps[k]=-ps[k]
        groups={}
        for p,r in todo.items():
            if r.startswith('poly:'):groups.setdefault(r.split(':')[1].lstrip('-').replace('absE','E'),set()).add(p)
    for key,targets in groups.items():
        with stage('rebuild-inherited',chart=tag,key=key,total=len(targets)):
            prefixes={p[:i] for p in targets for i in range(len(p))}
            stack=[('',coefficients(ps[key],[(0,1)]*4),[(0,1,1)]*4)]
            while stack:
                p,a,ends=stack.pop()
                if p in targets:
                    if key=='E':assert positive(a,ends) or positive(-a,ends)
                    elif key in ('P','R','penalty'):assert a.min()>=0
                    else:assert positive(a,ends)
                    checked[p]=[key,'0']
                    if len(checked)%500==0:save()
                else:
                    axis=(1,0,2,3)[len(p)%4];j,k,m=ends[axis]
                    for bit,z in enumerate(halves(a,axis)):
                        seq=p+str(bit)
                        if seq not in targets and seq not in prefixes:continue
                        e=ends.copy();e[axis]=(j+k,2*k,2*m) if bit else (2*j,j+k,2*m)
                        stack.append((seq,z,e))
            assert targets<=checked.keys()
            save()
    paths=sorted(set(todo)-checked.keys())
    with stage('joint-separators',chart=tag,total=len(paths)):
        keys=('E','gap1','gap2','penalty')
        degree=tuple(map(max,zip(*(ps[k].degree_list() for k in keys))))
        tables={};scales={}
        for k in keys:
            a=coefficients(ps[k],[(0,1)]*4,degrees=degree)
            b=max(1,int(abs(a).max())//(1<<39)+1);scales[k]=b
            tables[k]=(np.array(a//b,dtype=np.int64),np.array(-((-a)//b),dtype=np.int64))
        @lru_cache(maxsize=48)
        def net(p):
            if not p:return tables
            axis=(1,0,2,3)[(len(p)-1)%4]
            return {k:packed_halves(v,axis)[int(p[-1])] for k,v in net(p[:-1]).items()}
        last=monotonic()
        for i,p in enumerate(paths,1):
            t=net(p)
            for k in keys[1:]:
                c=fast(t[k],t['E'])
                if c is not None:
                    checked[p]=[k,str(Q(c)*scales[k]/scales['E'])];break
            else:pending.append(p)
            if i%500==0 or monotonic()-last>6:save();last=monotonic()
    assert set(checked)|set(pending)==set(todo);partition(list(checked)+pending+outside)
    print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],int(sys.argv[2]),sys.argv[3])
