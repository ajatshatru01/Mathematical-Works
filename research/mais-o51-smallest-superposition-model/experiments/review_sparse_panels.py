"""Rebuild binomial derivatives and certify full binary panels or retain their frontier."""
from verify_physical_diagonal import *
from mixed_sparse_panel import panel,split
def check(name,lo,hi,top):
    rootbox=panel(lo,hi,top)
    tree=ROOT/f'experiments/output/physical-{name}.json'
    data=json.loads(tree.read_text())
    assert data['source']==hashlib.sha256(Path(__file__).with_name('physical_diagonal.py').read_bytes()).hexdigest()
    rows=list(data['rows']);rest=data['pending']+data['queue']
    def cover(ps):accounting([dict(path=p) for p in ps],rest)
    cover(rows)
    try:cover(rows[1:])
    except AssertionError:pass
    else:raise AssertionError
    with stage('rebuild-polynomials'):fs=(rebuild(False),rebuild(True))
    counts=Counter();last=monotonic()
    def visit(X,n=0):
        try:why=cut(fs,X,True)
        except Empty:why='gradient'
        if why:counts[why]+=1;return
        assert n<12
        for child in halves(X,n%4):visit(child,n+1)
    with stage('review-physical',total=len(rows),unverified=len(rest)):
        for i,p in enumerate(rows,1):
            X=rootbox
            for j,bit in enumerate(p):X=halves(X,split(p[:j]))[int(bit)]
            visit(X)
            if i%5000==0 or monotonic()-last>5:emit('review',completed=i,total=len(rows));last=monotonic()
    return dict(bounds=[lo,hi,top],name=name,counts=counts,leaves=len(rows),unverified=rest,sources={s:hashlib.sha256(Path(__file__).with_name(s+'.py').read_bytes()).hexdigest() for s in ['review_sparse_panels','mixed_sparse_panel','verify_physical_diagonal','physical_diagonal']},input=hashlib.sha256(tree.read_bytes()).hexdigest(),missing_and_reversal_rejected=True,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,precision=ctx.prec)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    name=sys.argv[1]
    out=ROOT/f'certificates/sparse-panel-{name}-v1.json';assert not out.exists()
    z=check(name,*map(int,sys.argv[2:]));out.write_text(json.dumps(z,indent=2));print(json.dumps(z)[:400])
