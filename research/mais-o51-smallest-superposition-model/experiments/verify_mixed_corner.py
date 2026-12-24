"""Independent signal derivatives by expansion of each Laurent monomial."""
from mixed_corner_search import *
from math import factorial
from replay_affine_exact_cover import accounting
import platform,flint
ctx.prec=256
def hand(weak,large):
    X=t*t/a if weak else a
    if weak:
        P=((X+b)**4-b**4)/(12*X*t)
        loss=(1-q)*((1-X)**2/3+(X-1)*b+b**2/q+b**3/(3*t))+q*(sp.Rational(1,3)+P+P.diff(a)*a*a/t**2)
    else:
        loss=(sp.Rational(1,3)-q/4)*((1-a)**2+t**2)+(b-q*(1-a+t)/2)**2/q-(1-q)*(t-b)**3/(3*t)-q*(1+a)*(t-b)**4/(12*a*a*t)
    terms=sp.cancel(loss).expand().as_ordered_terms()
    def D(i,j,n):
        ans=0
        for term in terms:
            p=term.as_powers_dict()
            half=sp.Rational(p[t],2)
            ans+=term*sp.binomial(p[a]+half,i)*sp.binomial(half,j)*sp.binomial(p[b],n)
        return sp.expand(ans*factorial(i)*factorial(j)*factorial(n)/a**i/(t*t/a)**j/b**n)
    m=r if large and weak else q
    obj=dict(aa=D(2,0,0),ac=D(1,1,0)-D(0,1,0)/a,ab=m*D(1,0,1),ba=q*D(1,0,1)/m,bc=q*D(0,1,1)/m,bb=q*D(0,0,2),bias=D(0,0,1),ratio=(D(1,0,0)-D(0,1,0)*t*t/a**2)/t**2,cc=D(0,2,0)*((t/r)**2 if large else 1))
    for n in (3,4):
        val0=sum(comb(n,i)*comb(n-i,j)*D(i,j,n-i-j)*u**i*(B*m)**(n-i-j) for i in range(n+1) for j in range(n-i+1))
        obj[str(n)]=val0*t**(2*n-3)/q*((t/r)**2 if large else 1)
    return obj
def identity(weak,large):
    actual=expr(weak,large)
    old=hand(weak,large)
    sub={b:q*k if weak else q*t*t*h}
    for key,f in actual.items():
        full=f.subs(l,t/r if large else r/t).subs(x,(a-1)/t**2)
        rhs=old[key].subs(sub).subs(q,r*t)
        assert sp.cancel(full-rhs)==0,(weak,large,key)
        if key in ('3','4'):assert sp.cancel(full+rhs)!=0
        emit('derivative',weak=weak,large=large,key=key)
def run():
    reports=[]
    for large in (False,True):
        with stage('check-physical-identities',large=large):
            for weak in (False,True):identity(weak,large)
        file=ROOT/f'experiments/output/mixed-corner-{int(large)}e.json'
        info=json.loads(file.read_text());rows=info['rows']
        assert not info['pending'] and not info['queue'] and info['large']==large
        def cover(ps):accounting([dict(path=p) for p in ps],[])
        cover(rows)
        try:cover(list(rows)[1:])
        except AssertionError:pass
        else:raise AssertionError
        with stage('arb-replay',large=large,total=len(rows)):
            data=tables(large,True);cnt=Counter()
            def test(X,depth=0):
                why=cut(data,large,X)
                if why:cnt[why]+=1;return
                assert depth<10
                for child in parts(X,depth%4):test(child,depth+1)
            for i,p in enumerate(rows,1):
                X=root(large)
                for j,bit in enumerate(p):
                    axis=([1,0,0,2,1,0,2] if large else [2,1,2,0,1,2,3])[j%7]
                    if large and j>10 and X[0]>1:axis=[1,3,2,1,0][j%5]
                    X=parts(X,axis)[int(bit)]
                test(X)
                if i%25==0:emit('box',completed=i,total=len(rows))
            reports.append(dict(large=large,counts=cnt,leaves=len(rows),input=hashlib.sha256(file.read_bytes()).hexdigest()))
    return dict(replays=reports,missing_and_wrong_sign_rejected=True,precision=ctx.prec,python=platform.python_version(),flint=flint.__version__,sympy=sp.__version__,sources={s:hashlib.sha256(Path(__file__).with_name(s+'.py').read_bytes()).hexdigest() for s in ('verify_mixed_corner','mixed_corner_search','mixed_axis_jet')})
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/mixed-corner-32-v1.json';assert not out.exists()
    result=run();out.write_text(json.dumps(result,indent=2));print(json.dumps(result))
