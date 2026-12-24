"""Compare a continuous tube of common/common shapes with the two axes."""
from mixed_joint_strip import *
from audit_mixed_strip import independent_table
def run():
    src=ROOT/'certificates/common-positive-cusps-v1.json'
    with stage('derive-gaps'):
        ps=global_tests(normalized('strong'),normalized('common'))
        gaps=[ps[name] for name in ('gap1','gap2')]
        centers=[];errors=[]
        for r in json.loads(src.read_text())['rows']:
            assert r['code']=='++-+'
            a,t,b0,c=[F(x)*f for x,f in zip(r['center'][:4],r['factors'])]
            centers.append([F(r['S']),a,b0,c/a])
            rad=F(r['radius']);da,_,db,dc=[rad*f for f in r['factors'][:4]]
            assert a>da
            errors.append([F(0),da,db,(dc*a+c*da)/(a*(a-da))])
    def round0(x):return F(round(100000*x),100000)
    points=[[round0(x) for x in row] for row in centers]
    assert len(points)==3
    with stage('axis-bridge'):
        for den in [1000,5000,20000]:
            radius=F(1,den)
            assert all(abs(x-y)+e<radius for a,b,c in zip(points,centers,errors) for x,y,e in zip(a,b,c))
            work=[(0,1,''),(1,2,'')];results=[];failed=False
            while work:
                i,j,p=work.pop();m=2**len(p);t=int(p or '0',2)
                box=[]
                for x,y in zip(points[i],points[j]):
                    l=x+(y-x)*F(t,m);r=x+(y-x)*F(t+1,m)
                    box.append((min(l,r)-radius,max(l,r)+radius))
                assert all(0<l<r<1 for l,r in box)
                for idx,g in enumerate(gaps):
                    mat=independent_table(g.terms(),box)
                    if mat.min()>0:
                        assert (-mat).max()<0
                        results.append(dict(segment=i,path=p,axis=idx+1,min_scaled=str(mat.min())))
                        break
                else:
                    if len(p)>=9:failed=True;break
                    work.extend([(i,j,p+'0'),(i,j,p+'1')])
                if len(results)%10==0:emit('bridge-progress',radius=str(radius),certified=len(results),queued=len(work))
            if not failed:
                for i in (0,1):
                    rows=[dict(path=x['path']) for x in results if x['segment']==i]
                    accounting(rows,[])
                    try:accounting(rows[:-1],[])
                    except AssertionError:pass
                    else:raise AssertionError('lost segment')
                print('certified',len(results),radius,flush=True)
                return dict(points=[[str(x) for x in row] for row in points],radius=str(radius),rows=results,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),parent=hashlib.sha256(src.read_bytes()).hexdigest())
    raise AssertionError('tube unresolved')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/ordinary-common-bridge-v1.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2))
