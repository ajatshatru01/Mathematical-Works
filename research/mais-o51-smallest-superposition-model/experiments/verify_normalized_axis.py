"""Independent physical identities and complete or partial replay for expanded corners."""
from verify_mixed_corner import identity,accounting
from mixed_normalized_axis import *
from fractions import Fraction as Q
from time import monotonic
ctx.prec=256
def audit(i,name):
    large=bool(i)
    assert i in (0,1)
    s=Q(27,32);a0=Q(4,5);w0=Q(26,25);c0=Q(1,64)/s
    assert 1/(1-c0)**2<w0 and 2*w0*c0<(1-a0)**2
    assert (1-c0)/2>Q(49,100) and 1/(2*s**2)<Q(71,100)
    assert (w0/(2*s*a0**2)+2/a0)/(s-3*(1-s)/(4*s))<5
    assert (3*(1-s)*5/2+w0/a0**2)/s<4
    file=ROOT/f'experiments/output/mixed-corner-{name}.json'
    data=json.loads(file.read_text());rows=list(data['rows'])
    assert data['large']==large and not data['pending'] and not data['queue']
    assert data['source']==hashlib.sha256(Path(__file__).with_name('mixed_normalized_axis.py').read_bytes()).hexdigest()
    def check(ps):accounting([dict(path=p) for p in ps],[])
    check(rows)
    try:check(rows[1:])
    except AssertionError:pass
    else:raise AssertionError
    with stage('binomial-and-normalization',large=large):
        for weak in (False,True):identity(weak,large)
        models=tables(large,True)
    cnt=Counter();last=monotonic()
    def visit(X,n=0):
        why=cut(models,large,X)
        if why:cnt[why]+=1;return
        assert n<12
        for child in parts(X,n%3):visit(child,n+1)
    with stage('replay-corner',large=large,total=len(rows)):
        for j,p in enumerate(rows,1):
            X=root(large)
            for b0,bit in enumerate(p):
                dim=([1,0,0,2,1,0,2] if large else [2,1,2,0,1,2,0])[b0%7]
                if large and b0>10 and X[0]>1:dim=[1,0,2,1,0][b0%5]
                X=parts(X,dim)[int(bit)]
            visit(X)
            if j%2000==0 or monotonic()-last>6:
                emit('verified',completed=j,total=len(rows));last=monotonic()
    return dict(large=large,name=name,leaves=len(rows),counts=cnt,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),input=hashlib.sha256(file.read_bytes()).hexdigest(),missing_and_wrong_sign_rejected=True,precision=ctx.prec,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    i,name=sys.argv[1:]
    out=ROOT/f'certificates/mixed-normalized-{name}-v1.json';assert not out.exists()
    r0=audit(int(i),name);out.write_text(json.dumps(r0,indent=2));print(json.dumps(r0))
