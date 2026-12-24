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
    assert {p:rows[p][1] for p in rows if p in scalar}==reviewed(name,'mixed',data['lo'],data['hi'])
    checked.update(scalar)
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

def reviewed(name,tag,lo,hi):
    from audit_intermediate_leaves import digest
    result=json.loads((ROOT_OUT/f'validated-{name}.json').read_text())
    data=json.loads((ROOT_OUT/f'intermediate-{name}.json').read_text())
    assert result['finished'] and result['source']==hashlib.sha256(Path(__file__).with_name('audit_intermediate_leaves.py').read_bytes()).hexdigest()
    assert result['chart']==tag==data['tag'] and (lo,hi)==(data['lo'],data['hi'])
    assert result['completed']==len(data['rows']) and result['digest']==digest(data['rows'])
    assert not data['pending'] and not data['queue'] and data['state']['completed']==len(data['roots'])
    wrong=dict(data['rows']);wrong.pop(next(iter(wrong)))
    assert digest(wrong)!=result['digest']
    return data['rows']

def common(name):
    src=ROOT_OUT/f'intermediate-{name}.json'
    data=json.loads(src.read_text());lo,hi=data['lo'],data['hi']
    assert 0<lo<hi<=14
    rows=reviewed(name,'common',lo,hi)
    parent=ROOT/'certificates/interior-transverse-regularity-v1.json'
    assert data['parent']==hashlib.sha256(parent.read_bytes()).hexdigest()
    prev=json.loads(parent.read_text())['common']
    def active(p):
        a=p[1::4];j=int(a or '0',2)
        return 32*(j+1)>lo*(1<<len(a)) and 32*j<hi*(1<<len(a))
    assert not any(map(active,prev['high']))
    outside=prev['high']+[p for p,r in prev['low'].items() if not active(p) or r in ('E','P','R','penalty','gap1','gap2','swap','signal','negative')]
    def verify(ps):accounting([dict(path=p) for p in ps],outside)
    verify(rows)
    try:verify(list(rows)[1:])
    except AssertionError:pass
    else:raise AssertionError('missing leaf accepted')
    return dict(status='strict common/common singular global winners excluded',lower=str(F(lo,32)),upper=str(F(hi,32)),leaves=len(rows),parent=data['parent'],missing_leaf_rejected=True,counts=dict(Counter(rows.values())),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),input_hash=hashlib.sha256(src.read_bytes()).hexdigest())
def finish(tag,name):
    assert tag in ('common','mixed')
    with stage('validate-cover',chart=tag):
        report=(common if tag=='common' else audit)(name)
        report['review']=json.loads((ROOT_OUT/f'validated-{name}.json').read_text())
        prior=json.loads((ROOT/'certificates/ordinary-band-joins-v3.json').read_text())['bands'][tag]
        bottom=F(prior['through'])
        if tag=='common' and name=='c1114':
            file=ROOT/'certificates/common-band-c1011-v1.json'
            lower=json.loads(file.read_text())
            assert F(lower['lower'])==bottom and lower['source']==report['source']
            assert lower['input_hash']==hashlib.sha256((ROOT_OUT/'intermediate-c1011.json').read_bytes()).hexdigest()
            bottom=F(lower['upper'])
            report['previous']=hashlib.sha256(file.read_bytes()).hexdigest()
        assert F(report['lower'])==bottom<F(report['upper'])
        emit('verified-join',chart=tag,leaves=report['leaves'],endpoint=report['upper'])
        return report
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    tag,name=sys.argv[1:]
    out=ROOT/f'certificates/{tag}-band-{name}-v1.json';assert not out.exists()
    out.write_text(json.dumps(finish(tag,name),indent=2))
