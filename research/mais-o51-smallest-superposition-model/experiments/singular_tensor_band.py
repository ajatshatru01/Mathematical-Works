"""Exact rounded-down Bernstein restriction on a bounding dyadic rectangle."""
from singular_band_search import *
from audit_mixed_strip import independent_det,independent_table
from ordinary_exact_rectangle import convert
from ordinary_tensor import np,comb,lcm
from math import gcd
from itertools import product
import flint
def domain(prefix):
    return [(Q(int(p or '0',2),1<<len(p)),Q(int(p or '0',2)+1,1<<len(p))) for p in prefix]
def bits(p):return tuple(p[j::4] for j in (1,0,2,3))
def stem(paths):
    return tuple(os.path.commonprefix(list(v)) for v in zip(*(bits(p) for p in paths)))
def makegrid(terms,prefix):
    unweighted=convert(terms,domain(prefix))
    for j,n in enumerate(unweighted.shape):
        den=lcm(*(comb(n-1,i) for i in range(n)))
        factor=np.array([den//comb(n-1,i) for i in range(n)],dtype=object)
        shape=[1]*4;shape[j]=n
        unweighted*=factor.reshape(shape)
    peak=int(abs(unweighted).max());assert peak>0
    scalar=max(1,(peak+(1<<60)-1)//(1<<60))
    raw=np.array([int(v)//scalar for v in unweighted.ravel()],dtype=np.int64).reshape(unweighted.shape)
    assert abs(raw).max()<=2**60
    return raw,1,scalar
def downward(raw,axis):
    # For a lower bound the average rounded down stays below the true average.
    src=np.moveaxis(raw,axis,0);a=np.empty_like(src);b=np.empty_like(src)
    for j in range(len(src)):
        a[j]=src[0];b[-1-j]=src[-1]
        if len(src)>1:src=(src[1:]+src[:-1])>>1
    return np.moveaxis(a,0,axis),np.moveaxis(b,0,axis)
def run(tag,name,cap):
    src=ROOT_OUT/f'singular-{tag}-{name}.json';data=json.loads(src.read_text())
    assert len(data['roots'])==data['done'] and not data['stack']
    paths=data['pending'];root=stem(paths)
    target=ROOT_OUT/f'band-det-{tag}-{name}.json';assert not target.exists()
    with stage('fresh-determinant',chart=tag,total=len(paths),prefix=list(root)):
        terms=independent_det(tag)
        raw,err,scale=makegrid(terms,root)
    rows=[];pending=[];n=0;last=monotonic()
    def checkpoint():
        emit('det-progress',nodes=n,covered=sum(len(v[1]) for v in rows),total=len(paths),deferred=len(pending),panels=len(rows))
        tmp=target.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(parent=hashlib.sha256(src.read_bytes()).hexdigest(),scale=str(scale),prefix=root,rows=rows,pending=pending,visited=n,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,target)
    def visit(t,e,pre,ids):
        nonlocal n,last
        n+=1
        if n%50==0 or monotonic()-last>6:checkpoint();last=monotonic()
        if t.min()>0 or t.max() < -e:
            rows.append([pre,ids,1 if t.min()>0 else -1]);return
        if n>=cap:pending.extend(ids);return
        # Earlier cuts along axes with strong variation, skip empty children.
        choices=[]
        for j,p in enumerate(pre):
            if any(len(bits(paths[i])[j])<=len(p) for i in ids):continue
            groups=[[],[]]
            for i in ids:groups[int(bits(paths[i])[j][len(p)])].append(i)
            gain=int(np.max(np.abs(np.take(t,-1,axis=j)-np.take(t,0,axis=j))))
            choices.append((gain*(2 if not all(groups) else 1),j,groups))
        if not choices:pending.extend(ids);return
        _,j,groups=max(choices)
        for b,child in enumerate(downward(t,j)):
            if not groups[b]:continue
            pp=list(pre);pp[j]+=str(b)
            visit(child,e+t.shape[j]-1,pp,groups[b])
    with stage('adaptive-determinant',budget=cap):
        visit(raw,err,list(root),list(range(len(paths))))
        assert sorted(pending+[i for _,ids,_ in rows for i in ids])==list(range(len(paths)))
        checkpoint()
        print(json.dumps(dict(nodes=n,panels=len(rows),unresolved=len(pending),total=len(paths))))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
