"""Independent Laurent derivatives and directed replay of the sparse diagonal."""
from physical_diagonal import *
from replay_affine_exact_cover import accounting
from math import factorial
ctx.prec=256
def rebuild(mixed):
    P=((a+b)**4-b**4-(0 if mixed else (a+b-t)**4))/(12*a*t)
    f=(1-q)*((1-a)**2/3+(a-1)*b+b**2/q+b**3/(3*t))+q*(sp.Rational(1,3)+P-P.diff(a))
    g=sp.cancel((f.subs(b,q*z)-(1-a)**2/3)/q).expand()
    terms=g.as_ordered_terms()
    def D(i,j,k):
        s=0
        for term in terms:
            p=term.as_powers_dict()
            half=sp.Rational(p[t],2)
            s+=term*sp.binomial(p[a]+half,i)*sp.binomial(half,j)*sp.binomial(p[z],k)
        return sp.cancel((s/a**i/(t*t/a)**j/z**k).subs(t,a*d))
    out={'g':D(0,0,0)}
    for key in ('0','1','2','00','01','02','11','12','22'):
        ns=[key.count(str(i)) for i in range(3)]
        out[key]=D(*ns)*factorial(ns[0])*factorial(ns[1])*factorial(ns[2])
    for n in (3,4):
        out['D'+str(n)]=factorial(n)*sum(D(i,j,n-i-j)*u**i*v**j*B**(n-i-j) for i in range(n+1) for j in range(n+1-i))
    ref=formulas(mixed)
    assert set(out)==set(ref)
    for key,f in out.items():
        assert sp.cancel(f-ref[key])==0
        if key in ('D3','D4'):assert sp.cancel(f+ref[key])!=0
        emit('identity',key=key)
    return {k:compile1(sp.cancel(f)) for k,f in out.items()}
def run():
    with stage('independent-moments'):f=rebuild(False)
    src=ROOT/'experiments/output/physical-diag-a.json'
    data=json.loads(src.read_text())
    code=Path(__file__).with_name('physical_diagonal.py')
    assert data['source']==hashlib.sha256(code.read_bytes()).hexdigest()
    assert not data['queue'] and not data['pending']
    rows=list(data['rows'])
    def cover(paths):accounting([dict(path=p) for p in paths],[])
    cover(rows)
    try:cover(rows[1:])
    except AssertionError:pass
    else:raise AssertionError
    counts=Counter()
    def visit(X,n=0):
        try:why=cut((f,f),X,False)
        except Empty:why='gradient'
        if why:counts[why]+=1;return
        assert n<12
        for child in halves(X,n%4):visit(child,n+1)
    with stage('replay',total=len(rows)):
        for i,p in enumerate(rows,1):
            X=root(False)
            for j,bit in enumerate(p):X=halves(X,split(p[:j]))[int(bit)]
            visit(X)
            if i%200==0:emit('verified',completed=i,total=len(rows))
    return dict(counts=counts,leaves=len(rows),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),input=hashlib.sha256(src.read_bytes()).hexdigest(),missing_and_reversal_rejected=True,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,precision=ctx.prec)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    p=ROOT/'certificates/common-diagonal-16-v1.json';assert not p.exists()
    report=run();p.write_text(json.dumps(report,indent=2));print(json.dumps(report))
