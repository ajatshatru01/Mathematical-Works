"""Replay contracted boxes using independent monomial coefficients and negative controls."""
from physical_strip import *
import verify_physical_diagonal as vd
from replay_affine_exact_cover import accounting
ctx.prec=256
def review(name):
    tree=ROOT/f'experiments/output/strip-physical-{name}.json'
    data=json.loads(tree.read_text())
    code=Path(__file__).with_name('physical_strip.py')
    assert data['source']==hashlib.sha256(code.read_bytes()).hexdigest()
    mixed=data['mixed'];domain=data['domain'];assert tuple(domain) in strips(mixed)
    assert not data['queue'] and not data['pending']
    rows=data['rows']
    def cover(ps):accounting([dict(path=p) for p in ps],[])
    cover(rows)
    try:cover(list(rows)[1:])
    except AssertionError:pass
    else:raise AssertionError
    with stage('binomial-derivatives',mixed=mixed):
        old=vd.compile1
        try:
            vd.compile1=laurent
            f=vd.rebuild(False)
            fs=(f,vd.rebuild(True) if mixed else f)
        finally:vd.compile1=old
    cnt=Counter();last=monotonic()
    def visit(X,n=0):
        try:why=cut(fs,X,mixed)
        except Empty:why='empty'
        if why:cnt[why]+=1;return
        assert n<16
        for child in halves(X,n%4):visit(child,n+1)
    with stage('check-physical',total=len(rows)):
        for i,p in enumerate(rows,1):
            X=start(domain)
            for j,bit in enumerate(p):X=halves(X,axis(p[:j]))[int(bit)]
            visit(X)
            if i%2500==0 or monotonic()-last>5:emit('replay',completed=i,total=len(rows));last=monotonic()
    return dict(mixed=mixed,core=hashlib.sha256(Path(__file__).with_name('contract_physical.py').read_bytes()).hexdigest(),domain=data['domain'],leaves=len(rows),counts=cnt,input=hashlib.sha256(tree.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),missing_and_reversal_rejected=True,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,precision=ctx.prec)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    name=sys.argv[1]
    path=ROOT/f'certificates/strip-physical-{name}-v1.json';assert not path.exists()
    report=review(name);path.write_text(json.dumps(report,indent=2));print(json.dumps(report))
