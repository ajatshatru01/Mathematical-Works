"""Screening on the same partition, with directed expansion for interval operations."""
from ordinary_tensor import *
from flint import fmpz_mat
import gc
def fast_table(terms):
    deg=tuple(map(max,zip(*(e for e,c in terms))))
    arr=np.zeros(tuple(x+1 for x in deg),dtype=object)
    for e,c in terms:arr[tuple(e)]=int(c)
    for axis,n in enumerate(deg):
        # Exact rational-basis conversion by positive integer matrices.
        den=lcm(*(comb(n,j) for j in range(n+1)))
        M=fmpz_mat([[comb(k,j)*(den//comb(n,j)) for j in range(n+1)] for k in range(n+1)])
        cols=np.ascontiguousarray(np.moveaxis(arr,axis,0));values=cols.reshape(n+1,-1)
        for start in range(0,values.shape[1],4096):
            sub=values[:,start:start+4096]
            sub[:]=(M*fmpz_mat(sub.tolist())).tolist()
            emit('basis',axis=axis,columns=min(start+4096,values.shape[1]),total=values.shape[1])
        arr=np.moveaxis(cols,0,axis)
    return arr
def run(tag):
    src=ROOT_OUT/f'ordinary-cubic-{tag}-v1.json'
    out=ROOT_OUT/f'ordinary-cubic-grid-{tag}-1.json';assert not out.exists()
    paths,sha=source(tag)
    with stage('build-basis',chart=tag):
        terms=json.loads(src.read_text())['polynomial']
        v=fast_table(terms)
        del terms
        lower=widen(v.astype(float),-1);upper=widen(v.astype(float),1)
        del v
        gc.collect()
    for axis in sorted(range(4),key=lambda i:-lower.shape[i]):
        with stage('dyadic-projection',chart=tag,axis=axis):
            lower=collapse(lower,axis,5,-1)
            upper=collapse(upper,axis,5,1)
            assert (lower<=upper).all()
    det=json.loads((ROOT_OUT/f'ordinary-tensor-{tag}-1.json').read_text())
    rows={}
    for p in paths:
        i=address(p)
        if lower[i]>0 or upper[i]<0:rows[p]=1 if lower[i]>0 else -1
    pending=sorted(set(det['pending'])-set(rows))
    out.write_text(json.dumps(dict(cubic=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),parent=sha,rows=rows,pending=pending)))
    print(tag,'cubic',len(rows),'pending',len(pending),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('controls'):
        t=[([2,3,0,1],5),([0,1,2,0],-17),([0,0,0,0],1)]
        assert np.array_equal(fast_table(t),power_table(t,[2,3,2,1]))
    for tag in ('mixed','common'):run(tag)
