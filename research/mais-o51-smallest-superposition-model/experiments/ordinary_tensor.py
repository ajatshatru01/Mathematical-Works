"""Whole-polynomial Bernstein bounds on a four-axis dyadic grid.
Every tensor slice is enclosed independently. No sampled sign decisions.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from ordinary_schur_cover import *
from math import comb
from functools import lru_cache
def power_table(terms,deg):
    v=np.zeros(tuple(n+1 for n in deg),dtype=object)
    for e,c in terms:v[tuple(e)]=int(c)
    for i,n in enumerate(deg):
        den=lcm(*(comb(n,j) for j in range(n+1)))
        M=np.array([[comb(k,j)*(den//comb(n,j)) for j in range(n+1)] for k in range(n+1)],dtype=object)
        v=np.moveaxis(np.tensordot(M,v,axes=(1,i)),0,i)
    return v
def widen(v,side):
    assert np.isfinite(v).all()
    return v+side*(np.abs(v)*2.**-49+1.e-290)
def collapse(a,axis,levels,side):
    n=a.shape[axis]
    row=np.ascontiguousarray(np.moveaxis(a,axis,0))
    dest=np.empty((2**levels,*row.shape[1:]),dtype=np.float64)
    def visit(t,i,depth):
        if depth==levels:
            dest[i]=(np.min if side<0 else np.max)(t,axis=0);return
        left=np.empty_like(t);right=np.empty_like(t)
        for j in range(n):
            left[j]=t[0];right[-1-j]=t[-1]
            if j<n-1:t=widen((t[1:]+t[:-1])*.5,side)
        visit(left,2*i,depth+1);visit(right,2*i+1,depth+1)
    visit(row,0,0)
    return np.moveaxis(dest,0,axis)
def grid(terms,levels,order):
    deg=tuple(map(max,zip(*(e for e,c in terms))))
    with stage('integer-power-conversion',degrees=deg):v=power_table(terms,deg)
    lower=widen(v.astype(float),-1);upper=widen(v.astype(float),1)
    del v
    for axis in order:
        with stage('dyadic-projection',axis=axis,levels=levels):
            lower=collapse(lower,axis,levels,-1)
            upper=collapse(upper,axis,levels,1)
            assert (lower<=upper).all()
    return lower,upper
def address(path):
    return tuple(int(path[i::4],2) for i in (1,0,2,3))
def check():
    terms=[([2,0,0,0],4),([1,0,0,0],-4),([0,0,0,0],1)]
    a,b=grid(terms,2,(0,))
    assert a[1].item()<=0<=b[1].item() and a[0].item()>0 and a[2].item()<=0
    assert address('1000')==(0,1,0,0)
def run(tag):
    paths,sha=source(tag)
    infile=ROOT_OUT/f'schur-{tag}-v1.json'
    terms=json.loads(infile.read_text())['det']
    out=ROOT_OUT/f'ordinary-tensor-{tag}-1.json';assert not out.exists()
    result=dict(tag=tag,parent=sha,det_source=hashlib.sha256(infile.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),rows={})
    for order in [(1,0,3,2),(3,2,1,0)]:
        with stage('determinant',chart=tag,order=order):
            lower,upper=grid(terms,5,order)
            for p in paths:
                idx=address(p)
                if lower[idx]>0 or upper[idx]<0:
                    sign=1 if lower[idx]>0 else -1
                    if p in result['rows']:assert result['rows'][p][0]==sign
                    else:result['rows'][p]=[sign,order]
            result['pending']=[p for p in paths if p not in result['rows']]
            tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(result));os.replace(tmp,out)
            emit('grid-progress',chart=tag,excluded=len(result['rows']),unresolved=len(result['pending']),total=len(paths))
            print(tag,order,len(result['rows']),len(result['pending']),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    check()
    for tag in ('mixed','common'):run(tag)
