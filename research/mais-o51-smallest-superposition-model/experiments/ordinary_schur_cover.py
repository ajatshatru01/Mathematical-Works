"""Bound the ordinary Schur determinant on retained partition leaves."""
from scalar_schur_refine import *
from replay_affine_exact_cover import accounting
from pathlib import Path
import platform
ROOT_OUT=ROOT/'experiments/output'
def source(tag):
    path=ROOT_OUT/f'coupled-{tag}-20.json'
    data=json.loads(path.read_text());assert not data['frontier']
    accounting([dict(path=p) for p in data['rows']],[])
    return [p for p,r in data['rows'].items() if not r.startswith('poly:')],hashlib.sha256(path.read_bytes()).hexdigest()
def hull(lo,hi):
    """Each quotient is a rational Bernstein combination. Float suggests extrema, integers certify."""
    if hi[:,0].max()<=0:return 'signal'
    if lo[:,0].min()<=0:return None
    out=[]
    for i in (1,2,3):
        a=lo[:,i];b=hi[:,i]
        x=np.where(a<0,lo[:,0],hi[:,0]);y=np.where(b<0,hi[:,0],lo[:,0])
        low=float(np.min(a/x));high=float(np.max(b/y))
        # Certify the hull with integer products, avoiding any overflow.
        peak=int(max(abs(a).max(),abs(b).max(),x.max(),y.max()))
        m=max(1,(2**62-1)//max(peak,1))
        t=min(m,2**36)
        u=int(np.floor(low*t))-1;v=int(np.ceil(high*t))+1
        if max(abs(u),abs(v))>m:
            t=int(m/(1+max(abs(low),abs(high))))
            if t<1:return None
            u=int(np.floor(low*t))-1;v=int(np.ceil(high*t))+1
        if max(abs(u),abs(v),t)>m:return None
        assert (a*t>=x*u).all() and (b*t<=y*v).all()
        out.append(arb(u).union(arb(v))/t)
    return out
def build(tag):
    ps=expressions(tag);deg=tuple(map(max,zip(*(z.degree_list() for z in ps))))
    coeff=[coefficients(p,[(0,1)]*3,with_scale=True,degrees=deg) for p in ps]
    den=lcm(*(int(n) for _,n in coeff))
    table=np.stack([v*(den//int(n)) for v,n in coeff],axis=3)
    arr=packed(table)
    @lru_cache(maxsize=96)
    def restrict(path):
        if not path:return arr
        return packed_halves(restrict(path[:-1]),path[-1][0])[path[-1][1]]
    @lru_cache(maxsize=50000)
    def bounds(path):
        lo,hi=restrict(path)
        return hull(lo.reshape(-1,4),hi.reshape(-1,4))
    return bounds
def reason(left,right):
    if left=='signal' or right=='signal':return 'signal'
    if left is None or right is None:return 'denominator'
    A,B,C=[x+y for x,y in zip(left,right)]
    if A<0 or C<0:return 'negative'
    det=A*C-B*B
    if det>0:return 'positive-det'
    if det<0:return 'negative-det'
    return 'open-det'
def main(tag,fs):
    paths,sha=source(tag)
    out=ROOT_OUT/f'ordinary-schur-{tag}-v1.json';assert not out.exists()
    rows={};last=monotonic()
    def save():
        counts=Counter(rows.values())
        emit('ordinary-progress',chart=tag,completed=len(rows),total=len(paths),counts=dict(counts))
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),parent=sha,chart=tag,counts=counts,rows=rows,total=len(paths),python=platform.python_version())))
        os.replace(tmp,out)
    for p in paths:
        rows[p]=reason(fs['strong'](project(p,2)),fs[tag](project(p,3)))
        if len(rows)%1000==0 or monotonic()-last>=10:save();last=monotonic()
    save();print(tag,Counter(rows.values()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('controls'):
        assert reason([arb(1),arb(1),arb(1)],[arb(0)]*3)=='open-det'
        assert reason([arb(1),arb(0),arb(1)],[arb(0)]*3)=='positive-det'
        assert reason([arb(1),arb(2),arb(1)],[arb(0)]*3)=='negative-det'
    with stage('strong-table'):fs={'strong':build('strong')}
    for tag in ['mixed','common']:
        with stage('ordinary-scan',chart=tag):
            fs[tag]=build(tag);main(tag,fs)
