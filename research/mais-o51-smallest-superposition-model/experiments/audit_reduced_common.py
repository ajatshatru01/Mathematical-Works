"""Independent polarized cubic via Laurent coefficients for every residual path."""
from physical_reduced_fourth import *
from audit_hybrid_common import direct_bounds,scale_identity
from audit_common_low import fraction_box
from replay_affine_exact_cover import accounting
from math import factorial
ctx.prec=256
def build_verified():
    scale_identity()
    P=((a+b)**4-b**4-(a+b-t)**4)/(12*a*t)
    F=(1-q)*((1-a)**2/3+(a-1)*b+b**2/q+b**3/(3*t))+q*(sp.Rational(1,3)+P-P.diff(a))
    G=sp.cancel((F.subs(b,q*z)-(1-a)**2/3)/q).expand()
    terms=[(m,m.as_powers_dict()) for m in G.as_ordered_terms()]
    from functools import lru_cache
    @lru_cache(None)
    def deriv(i,j,k):
        s=0
        for term,p0 in terms:
            h0=sp.Rational(p0[t],2)
            s+=term*sp.binomial(p0[a]+h0,i)*sp.binomial(h0,j)*sp.binomial(p0[z],k)
        return sp.cancel((s*factorial(i)*factorial(j)*factorial(k)/a**i/(t*t/a)**j/z**k).subs(t,a*d))
    def polar(n,delta=(0,0,0)):
        return sp.cancel(sum(comb(n,i)*comb(n-i,j)*u**i*v**j*B**(n-i-j)*deriv(i+delta[0],j+delta[1],n-i-j+delta[2]) for i in range(n+1) for j in range(n-i+1)))
    ref=formulas(False);out={'g':G.subs(t,a*d)}
    for key in ('0','1','2','00','01','02','11','12','22'):
        out[key]=deriv(*(key.count(str(j)) for j in range(3)))
    for n in (3,4):out['D'+str(n)]=polar(n)
    for i,var in enumerate((u,v,B)):
        out[str(var)]=polar(2,tuple(int(i==j) for j in range(3)))
        ref[str(var)]=ref['D3'].diff(var)/3
    assert set(out)==set(ref)
    for key,g in out.items():
        assert sp.cancel(g-ref[key])==0
        if key in ('u','v','B','D4'):assert sp.cancel(g+ref[key])!=0
        emit('verified-coefficient',field=key)
    return {key:laurent(sp.cancel(g)) for key,g in out.items()}
def run(names):
    with stage('polarized-moments'):f=build_verified()
    results={}
    for name in names:
        src=ROOT/f'experiments/output/intermediate-{name}.json'
        info=json.loads(src.read_text());paths=info['pending']
        assert paths and len(set(paths))==len(paths)
        counts=Counter();pending=[];last=monotonic();n=0
        with stage('residual',tree=name,total=len(paths)):
            for i,p in enumerate(paths,1):
                todo=[p]
                while todo:
                    y0=todo.pop();n+=1
                    try:why=cut((f,f),direct_bounds(fraction_box(y0)),False)
                    except Empty:why='empty'
                    except Wide:why=None
                    if why:counts[why]+=1
                    elif len(y0)-len(p)>=12:pending.append(y0)
                    else:todo.extend([y0+'1',y0+'0'])
                    if monotonic()-last>6:
                        emit('reduced',completed=i-1,total=len(paths),tested=n,open=len(pending));last=monotonic()
                    if len(pending)>20:raise AssertionError(pending[:2])
            assert not pending
            emit('done',completed=len(paths),tested=n,counts=dict(counts))
        results[name]=dict(input=hashlib.sha256(json.dumps(paths).encode()).hexdigest(),roots=len(paths),counts=counts,tested=n)
    return dict(results=results,reversed_derivatives_rejected=True,sources={s:hashlib.sha256(Path(__file__).with_name(s+'.py').read_bytes()).hexdigest() for s in ('audit_reduced_common','physical_reduced_fourth','audit_hybrid_common')},precision=ctx.prec,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    label=sys.argv[1]
    path=ROOT/('experiments/output' if label.startswith('test') else 'certificates')/f'reduced-common-{label}.json'
    assert not path.exists()
    report=run(sys.argv[2:]);path.write_text(json.dumps(report,indent=2));print(json.dumps(report))
