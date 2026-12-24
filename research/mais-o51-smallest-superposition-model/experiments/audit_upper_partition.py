"""Verify a partial cover and account for every outstanding subtree."""
from audit_intermediate_band import *
from singular_tensor_band import stem,domain,bits
from time import monotonic
def verify(data,det):
    lo=data['lo'];assert 0<lo<32 and data['hi']==32
    for p in data['outside']:
        a=p[1::4]
        assert 32*(int(a or '0',2)+1)<=lo*(1<<len(a))
    assert sorted(data['pending'])==sorted(det['pending']+list(det['rows']))
    accounting([dict(path=p) for p in list(data['rows'])+list(det['rows'])],det['pending']+data['outside'])

def run(name):
    src=ROOT_OUT/f'upper-{name}.json';file=ROOT_OUT/f'upper-det-{name}.json'
    data=json.loads(src.read_text());det=json.loads(file.read_text())
    assert det['parent']==hashlib.sha256(src.read_bytes()).hexdigest()
    tag=data['state']['chart'];rows=data['rows']
    assert tag in ('common','mixed') and data['lo']==dict(common=14,mixed=27)[tag]
    verify(data,det)
    try:verify(data,dict(det,pending=det['pending'][1:]))
    except AssertionError:pass
    else:raise AssertionError
    checked=set()
    with stage('reconstruct-and-check-objective',total=len(rows)):
        polys=global_tests(normalized('strong'),normalized(tag))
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

    assert set(rows)==checked
    with stage('determinant-audit',total=len(det['rows'])):
        terms=independent_det(tag)
        groups={}
        for p in data['pending']:groups.setdefault(p[:6],[]).append(p)
        done=0;false=False;last=monotonic()
        for ids in groups.values():
            pre=stem(ids)
            todo=[p for p in ids if p in det['rows']]
            if not todo:continue
            raw=independent_table(terms,domain(pre))
            scale=max(1,int(abs(raw).max())//(1<<60)+1)
            low=np.array(raw//scale,dtype=np.int64)
            high=np.array(-((-raw)//scale),dtype=np.int64)
            assert max(abs(low).max(),abs(high).max())<=1<<60
            stack=[(list(pre),todo,(low,high))]
            while stack:
                box,paths,table=stack.pop()
                rem=[]
                for p in paths:
                    sig=det['rows'][p];assert sig in (1,-1)
                    key='positive' if sig==1 else 'negative'
                    if (table[0].min()>0 if sig==1 else table[1].max()<0):
                        check_sign(table,key)
                        if not false:
                            try:check_sign(table,'negative' if sig==1 else 'positive')
                            except AssertionError:false=True
                            else:raise AssertionError
                        done+=1
                    else:rem.append(p)
                if rem:
                    assert any(len(z)<5 for z in box),rem[0]
                    axis=min(range(4),key=lambda j:len(box[j]))
                    for bit,t in enumerate(packed_halves(table,axis)):
                        b=box.copy();b[axis]+=str(bit)
                        sub=[p for p in rem if bits(p)[axis].startswith(b[axis])]
                        if sub:stack.append((b,sub,t))
                if monotonic()-last>6:emit('det',completed=done,total=len(det['rows']));last=monotonic()
            emit('det',completed=done,total=len(det['rows']))
        assert false and done==len(det['rows'])
    return dict(status='partial partition only',tag=tag,lo=data['lo'],hi=32,polynomial=len(rows),determinant=done,open=len(det['pending']),by_s=Counter(int(p[1::4],2) for p in det['pending']),missing_and_opposite_rejected=True,inputs=[hashlib.sha256(p.read_bytes()).hexdigest() for p in (src,file)],source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    name=sys.argv[1];out=ROOT/f'certificates/upper-partition-{name}-v1.json';assert not out.exists()
    result=run(name);out.write_text(json.dumps(result,indent=2));print(json.dumps(result))
