"""Independent common derivatives, bounding box inequalities and replay."""
from common_extended_axis import *
from replay_affine_exact_cover import accounting
ctx.prec=256
def run():
    S=Q(23,31);C=1/(64*S);W=1/(1-C)**2;A0=Q(79,100)
    assert W<Q(21,20) and 2*W*C<(1-A0)**2
    assert 2*S*S*Q(7,8)>Q(19,20) and 8/(Q(31,8)*A0)<Q(27,10)
    assert (4*S/Q(27,10)-(1-S))**2>Q(21,20)/(2*A0)
    src=ROOT/'experiments/output/common-extended-b.json'
    tree=json.loads(src.read_text());rows=list(tree['rows'])
    assert tree['source']==hashlib.sha256(Path(__file__).with_name('common_extended_axis.py').read_bytes()).hexdigest()
    assert not tree['pending'] and not tree['queue']
    def cover(ps):accounting([dict(path=p) for p in ps],[])
    cover(rows)
    try:cover(rows[1:])
    except AssertionError:pass
    else:raise AssertionError
    with stage('affine-derivatives'):
        alt=models(True);ref=models(False)
        for x1,x2 in zip(alt,ref):
            assert all(sp.cancel(i-j)==0 for i,j in zip(x1,x2))
            assert sp.cancel(x1[5]+x2[5])!=0
        data=[list(map(bern,row)) for row in alt]
    cnt=Counter();last=monotonic()
    def visit(X,n=0):
        why=cut(data,X)
        if why:cnt[why]+=1;return
        assert n<12
        for child in children(X,n%6):visit(child,n+1)
    with stage('common-replay',total=len(rows)):
        for i,p in enumerate(rows,1):
            X=initial()
            for j,bit in enumerate(p):X=children(X,split(p[:j]))[int(bit)]
            visit(X)
            if i%5000==0 or monotonic()-last>5:emit('review',completed=i,total=len(rows));last=monotonic()
    return dict(leaves=len(rows),counts=cnt,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),input=hashlib.sha256(src.read_bytes()).hexdigest(),missing_and_wrong_sign_rejected=True,precision=ctx.prec,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/common-extended-v1.json';assert not out.exists()
    report=run();out.write_text(json.dumps(report,indent=2));print(json.dumps(report))
