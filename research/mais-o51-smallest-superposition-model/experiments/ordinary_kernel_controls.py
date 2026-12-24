"""Replay certified root boxes in the new normalized charts. Compatibility, not coverage."""
from ordinary_cubic_map import *
from flint import arb,ctx
from fractions import Fraction
ctx.prec=384
def ball(v):
    x=Fraction(v);return arb(x.numerator)/x.denominator
def evaluate(terms,xx):
    # Sparse sum of interval products.
    powers=[[v**j for j in range(max(e[i] for e,c in terms)+1)] for i,v in enumerate(xx)]
    p,q,r,t=powers;val=arb(0)
    for (i,j,l,m),c in terms:val+=c*p[i]*q[j]*r[l]*t[m]
    return val
def run():
    records=[]
    for name in ['interior-cusp-examples-v1','common-positive-cusps-v1']:
        records+=json.loads((ROOT/f'certificates/{name}.json').read_text())['rows']
    results=[]
    for tag in ['mixed','common']:
        data=json.loads((folder/f'ordinary-cubic-{tag}-v1.json').read_text())
        orig=folder/f'schur-{tag}-v1.json'
        assert hashlib.sha256(orig.read_bytes()).hexdigest()==data['parent']
        pol=json.loads(orig.read_text())
        for row in records:
            if (row['code']=='++--')!=(tag=='mixed'):continue
            with stage('root-check',chart=tag,S=row['S']):
                rad=ball(row['radius'])
                d0,T,H,K,W,C,y,i,j=[f*(ball(x)+arb(0,rad)) for x,f in zip(row['center'],row['factors'])]
                k0=K/d0 if tag=='common' else (1-K)/(1-d0)
                point=[ball(row['S']),d0,H,k0]
                assert all(x>0 and x<1 for x in point)
                velocity=[evaluate(p,point) for p in data['velocity']]
                expected=[1,i,(j-k0)/d0 if tag=='common' else (k0-j)/(1-d0)]
                assert not velocity[0].contains(0)
                for z,v in zip(velocity,expected):assert (z/velocity[0]-v).contains(0)
                assert not (velocity[1]/velocity[0]-i-1).contains(0)
                for name,p in [('bias',pol['E']),('det',pol['det']),('cubic',data['polynomial'])]:
                    v=evaluate(p,point)
                    assert v.contains(0) and not (v+1).contains(0),(name,v)
                    emit('root-compatible',chart=tag,S=row['S'],quantity=name,enclosure=str(v))
                results.append([tag,row['S']]);print('passed',results[-1],flush=True)
    assert len(results)==5
    return dict(status='five root boxes compatible; displaced cubic and kernel rejected',records=results,scope='formula controls only',source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/ordinary-kernel-controls-v1.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2))
