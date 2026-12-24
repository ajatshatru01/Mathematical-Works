"""Independently verify disjoint batches of scalar leaves with a replayable path digest."""
from signal_free_search import jet,test_box,box,ROOT_OUT,stage,emit,Path,json,hashlib,sys,Counter,os,monotonic
from audit_paired_cubic import differentiated,prove,Loose,Empty,ctx,flint,sp,platform
ctx.prec=224
def digest(rows):return hashlib.sha256(json.dumps(sorted(rows.items())).encode()).hexdigest()
def check(rows):
    with stage('mixed-scalar-models'):
        fs={t:jet(t) for t in ('strong','mixed')}
        f,g=map(differentiated,('strong','mixed'))
    counts=Counter()
    def replay(p,reason,depth=0):
        if reason=='paired':
            try:counts[prove(f,g,tuple(p[j::4] for j in (1,0,2,3)),'mixed')]+=1;return
            except Empty:counts['empty']+=1;return
            except Loose:pass
        why=test_box(fs,'mixed',box(p))
        if why not in ('wide','retain'):counts[why]+=1;return
        assert depth<10,p
        for bit in '01':replay(p+bit,reason,depth+1)
    with stage('scalar-increment',total=len(rows)):
        last=monotonic()
        for i,(p,v) in enumerate(sorted(rows.items()),1):
            replay(p,v)
            if i%300==0 or i==len(rows) or monotonic()-last>8:
                emit('checked',completed=i,total=len(rows),counts=dict(counts));last=monotonic()
    return dict(digest=digest(rows),length=len(rows),counts=counts,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,precision=ctx.prec)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    start,end=map(int,sys.argv[1:3]);src=ROOT_OUT/'mixed-tail-m24a.json'
    rows=json.loads(src.read_text())['rows']
    assert 0<=start<end<=len(rows)
    out=ROOT_OUT/f'mixed-replay-{start}-{end}.json';assert not out.exists()
    report=check(dict(list(rows.items())[start:end]))
    out.write_text(json.dumps(report,indent=2));print(json.dumps(report))
