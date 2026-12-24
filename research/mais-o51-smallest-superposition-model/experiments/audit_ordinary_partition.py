"""Independent whole-strip proof from exact cell witnesses and direct Hessian."""
from audit_mixed_strip import *
import platform
def audit_partition(code):
    data=json.loads((ROOT_OUT/f'mixed-joint-{code}.json').read_text())
    split=json.loads((ROOT_OUT/f'ordinary-det-partition-{code}.json').read_text())
    upper=F(data['upper']);assert upper==F(code.replace('_','/')) and F(7,16)<upper<1
    rows=data['rows'];pending=data['pending']
    paths=[dict(path=p) for p in rows]
    accounting(paths,pending)
    try:accounting(paths,pending[:-1])
    except AssertionError:pass
    else:raise AssertionError('omitted leaf accepted')
    assert not split['pending'] and sorted(i for ids,sig in split['resolved'] for i in ids)==list(range(len(pending)))
    with stage('physical-axis-tests'):
        ps=global_tests(normalized('strong'),normalized('mixed'))
        signed={key:(-ps[key] if key in ('P','R','penalty') else ps[key]) for key in ('E','gap1','gap2','P','R','penalty')}
        degrees=tuple(map(max,zip(*(p.degree_list() for p in signed.values()))))
        domain=[(F(7,16),upper)]+[(0,1)]*3
        seen=0
        for key in sorted(set(reason[0] for reason in rows.values())):
            targets={p for p,r in rows.items() if r[0]==key}
            prefixes={p[:i] for p in targets for i in range(len(p))}
            stack=[('',coefficients(signed[key],domain,degrees=degrees),coefficients(ps['E'],domain,degrees=degrees),[(1,2,3)]+[(0,1,1)]*3)]
            while stack:
                p,a,b,e=stack.pop()
                if p in targets:
                    if key=='E':assert positive(a,e) or positive(-a,e)
                    else:
                        c=F(rows[p][1]);z=a*c.denominator+b*c.numerator
                        assert positive(z,e) or (key in ('P','R','penalty') and z.min()>=0)
                    seen+=1
                    if seen%50==0:emit('checked',count=seen,total=len(rows))
                elif p in prefixes:
                    j=(len(p)+1)%4;l,r,m=e[j]
                    for i,(u,v) in enumerate(zip(halves(a,j),halves(b,j))):
                        ends=e.copy();ends[j]=(l+r,2*r,2*m) if i else (2*l,l+r,2*m)
                        stack.append((p+str(i),u,v,ends))
        assert seen==len(rows)
    with stage('direct-determinant'):
        terms=independent_det('mixed')
        bounds=[]
        for ids,sig in split['resolved']:
            assert sig in (-1,1) and ids
            panel=[]
            for i in ids:
                box=[]
                for j,axis in enumerate((3,0,1,2)):
                    bits=pending[i][axis::4];n=2**len(bits);a=int(bits or '0',2)
                    x,y=domain[j];span=F(y-x)/n;box.append((x+a*span,x+(a+1)*span))
                panel.append(box)
            hull=hullbox(panel)
            z=independent_table(terms,hull)*sig
            assert z.min()>0 and (-z).min()<0
            bounds.append(dict(box=[[str(x),str(y)] for x,y in hull],sign=sig,minimum_scaled=str(z.min())))
            emit('determinant-hull',completed=len(bounds),total=len(split['resolved']))
    return dict(lower='7/16',upper=str(upper),status='strict mixed singular winners excluded',inputs=data,groups=split,bounds=bounds,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/f'certificates/mixed-ordinary-{sys.argv[1]}-v1.json';assert not out.exists()
    out.write_text(json.dumps(audit_partition(sys.argv[1]),indent=2))
