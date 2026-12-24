"""Independent verification of a flattened mixed-band cover. No search state used."""
from audit_mixed_strip import *
import platform
from integer_bernstein_cover import packed_halves
from collections import Counter
def intervals(p):
    return tuple(p[j::4] for j in (1,0,2,3))
def verify_partition(data):
    rows=data['rows'];extra=data['outside']
    accounting([dict(path=p) for p in rows],extra)
    lo,hi=data['lo'],data['hi'];assert 0<lo<hi<32
    for p in extra:
        b=p[1::4];k=int(b or '0',2);r=2**len(b)
        assert 32*(k+1)<=lo*r or 32*k>=hi*r
def check_sign(z,sig):
    if sig=='positive':assert z[0].min()>0
    else:assert sig=='negative' and z[1].max()<0
def audit(name):
    src=ROOT_OUT/f'mixed-band-proof-{name}.json';data=json.loads(src.read_text())
    rows=data['rows'];verify_partition(data)
    try:verify_partition(dict(data,rows=dict(list(rows.items())[1:])))
    except AssertionError:pass
    else:raise AssertionError('omitted leaf accepted')
    checked=set()
    with stage('reconstruct-and-check-objective',total=len(rows)):
        polys=global_tests(normalized('strong'),normalized('mixed'))
        for key in ('P','R','penalty','swap'):polys[key]=-polys[key]
        degree=tuple(map(max,zip(*(polys[k].degree_list() for k in ('E','penalty','gap1','gap2')))))
        for key in polys:
            paths={p for p,v in rows.items() if v[0]==key}
            if not paths:continue
            prefixes={p[:j] for p in paths for j in range(len(p))}
            deg=degree if key in ('gap1','gap2','penalty') else None
            a=coefficients(polys[key],[(0,1)]*4,degrees=deg)
            b=coefficients(polys['E'],[(0,1)]*4,degrees=deg) if deg else None
            stack=[('',a,b,[(0,1,1)]*4)]
            while stack:
                p,a,b,e=stack.pop()
                if p in paths:
                    if key=='E':assert positive(a,e) or positive(-a,e)
                    else:
                        u=F(rows[p][1])
                        if u:assert b is not None
                        z=a*u.denominator+(b*u.numerator if u else 0)
                        assert positive(z,e) or (key in ('P','R','penalty') and z.min()>=0),(p,key)
                    checked.add(p)
                    if len(checked)%100==0:emit('objective',completed=len(checked),total=len(rows))
                elif p in prefixes:
                    j=(1,0,2,3)[len(p)%4];l,r,m=e[j]
                    for i,(u,v) in enumerate(zip(halves(a,j),halves(b,j) if b is not None else [None,None])):
                        ends=e.copy();ends[j]=(l+r,2*r,2*m) if i else (2*l,l+r,2*m)
                        stack.append((p+str(i),u,v,ends))
    scalar={p for p,v in rows.items() if v[0]=='scalar'}
    with stage('scalar-replay',total=len(scalar)):
        from signal_free_search import jet,test_box
        from singular_band_search import box as coords
        fs={t:jet(t) for t in ('strong','mixed')}
        def replay(p,depth=0):
            reason=test_box(fs,'mixed',coords(p))
            if reason in ('wide','retain'):
                assert depth<8,p
                replay(p+'0',depth+1);replay(p+'1',depth+1)
        for i,p in enumerate(sorted(scalar),1):
            replay(p);checked.add(p)
            if i%100==0:emit('scalar-replay',completed=i,total=len(scalar))
    todo=set(rows)-checked
    with stage('rebuild-determinant',total=len(todo)):
        terms=independent_det('mixed')
        pre=[os.path.commonprefix(list(v)) for v in zip(*(intervals(p) for p in todo))]
        box=[(F(int(x or '0',2),2**len(x)),F(int(x or '0',2)+1,2**len(x))) for x in pre]
        a=independent_table(terms,box)
        den=int(abs(a).max())//(1<<59)+1
        lower=np.array(a//den,dtype=np.int64);upper=np.array(-((-a)//den),dtype=np.int64)
        assert max(abs(lower).max(),abs(upper).max())<=1<<59
        # Use the original index for the split axis even when stripping fixed bits.
        paths={tuple(((1,0,2,3)[i%4],int(bit)) for i,bit in enumerate(p) if i//4>=len(pre[(1,0,2,3)[i%4]])):p for p in todo}
        assert len(paths)==len(todo)
        prefixes={p[:i] for p in paths for i in range(len(p))}
        children_by_path={}
        for seq in paths:
            for i,(j,bit) in enumerate(seq):
                assert children_by_path.setdefault(seq[:i],j)==j
    with stage('integer-determinant-replay',total=len(todo)):
        stack=[((),(lower,upper))];n=0;false=False
        while stack:
            seq0,t=stack.pop()
            if seq0 in paths:
                p=paths[seq0];key=rows[p][0]
                check_sign(t,key)
                if not false:
                    try:check_sign(t,'negative' if key=='positive' else 'positive')
                    except AssertionError:false=True
                    else:raise AssertionError('wrong sign')
                checked.add(p);n+=1
                if n%50==0:emit('det-replay',completed=n,total=len(todo))
                continue
            axis=children_by_path[seq0]
            for bit,child in enumerate(packed_halves(t,axis)):
                u=seq0+((axis,bit),)
                if u in paths or u in prefixes:stack.append((u,child))
        assert false and checked==set(rows)
    return dict(status='strict mixed singular global winners excluded',lower=str(F(data['lo'],32)),upper=str(F(data['hi'],32)),counts=dict(Counter(v[0] for v in rows.values())),leaves=len(rows),input_hash=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),wrong_sign_and_missing_leaf_rejected=True,python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/f'certificates/mixed-band-{sys.argv[1]}-v1.json';assert not out.exists()
    out.write_text(json.dumps(audit(sys.argv[1]),indent=2))
