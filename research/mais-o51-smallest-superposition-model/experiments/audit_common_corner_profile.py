"""Check the common-corner cubic with an independently expanded affine loss."""
from common_corner_profile import *
from itertools import product
from fractions import Fraction as Q
from time import monotonic
from collections import Counter
ctx.prec=224
def independent(weak):
    x=t*t/a if weak else a
    F=(sp.Rational(1,3)-q/4)*((1-x)**2+t*t)+(b-q*(1-x+t)/2)**2/q-(1-q)*(t-b)**3/(3*t)-q*(1+x)*(t-b)**4/(12*x*x*t)
    f=F.expand()
    def sub(z):return sp.cancel(z.subs({b:t-t*t*k if weak else t*t*h,q:t*r}))
    vec=[t*A,1,t*B if weak else t*t*B]
    var=[a,t,b]
    def D(*idx):return f.diff(*(var[i] for i in idx))
    p=[sub(D(0,0)),sub(D(0,2)),sub(t*D(2,2)),sub(D(0,1)/t),sub(D(1,2)/(1 if weak else t))]
    cu=sum(D(i,j,l)*vec[i]*vec[j]*vec[l] for i,j,l in product(range(3),repeat=3))
    p.append(sp.cancel(sub(t*cu)+2*a*a*k*r/t) if weak else sub(cu/t))
    return p
def bern(f):
    # Rectangular Horner evaluation. Monomial denominators have fixed signs.
    co=sp.Poly(sp.numer(f),t,a,r,h,k,A,B,domain=sp.ZZ)
    den=sp.Poly(sp.denom(f),t,a,r,h,k,A,B,domain=sp.ZZ)
    assert len(den.terms())==1
    def horner(p):
        def rec(items):
            if not items[0][0]:return str(int(items[0][1]))
            groups={}
            for e,c in items:groups.setdefault(e[0],[]).append((e[1:],c))
            z='X[%d]'%(7-len(items[0][0]))
            expr=rec(groups[max(groups)])
            for i in range(max(groups)-1,-1,-1):
                expr='('+expr+'*'+z+('+'+rec(groups[i]) if i in groups else '')+')'
            return expr
        return rec(p.terms())
    return eval('lambda X: ('+horner(co)+')/('+horner(den)+'*arb(1))',{'arb':arb})
def check(pair,X):
    T,C,R,H,K,W=X
    (aa,ab,bb,at,bt),(cc,cd,dd,ct,dt)=[[p(X) for p in row[:5]] for row in pair]
    if not (bb>0 and dd>0):return None
    pivot=aa+W*cc-T*(ab**2/bb+W*cd**2/dd)
    if not pivot>0:return None
    V=(ab*T*bt/bb-at+W*(cd*dt/dd-ct))/pivot
    U=-(bt+ab*V)/bb;Z=-(dt+T*cd*V)/dd
    first=pair[0][-1](X[:5]+[V,U])
    second=pair[1][-1](X[:5]+[V,Z])-2*C**2*R*max(arb(0),K.lower())/T.upper()
    bound=T*first+max(W.lower()/T.upper(),(R*C/16).lower())*second
    return (pivot,second,bound) if second<0 and bound<0 else None
def run(size):
    with stage('original-and-affine-identity'):
        tables=[]
        for weak in (False,True):
            ps=independent(weak);ref=build(weak)
            assert all(sp.cancel(i-j)==0 for i,j in zip(ps,ref))
            assert sp.cancel(ps[-1]+ref[-1])!=0
            tables.append(list(map(bern,ps)))
    if size==16:
        domain=[(0,'1/15'),('9/10','16/15'),('8/5','23/10'),(0,'21/10'),(0,'10/9'),(0,'101/100')]
    else:
        assert size==32
        domain=[(0,'1/31'),('19/20','32/31'),('9/5','13/6'),(0,2),(0,'20/19'),(0,'101/100')]
    domain=[(Q(i),Q(j)) for i,j in domain]
    def cell(i,m,j):
        x,y=domain[j]
        return bounds(str(x+(y-x)*i/m),str(x+(y-x)*(i+1)/m))
    counts=[2,2,2,2,16,2]
    todo=list(product(*map(range,counts)));miss=[];ok=Counter();tested=0;last=monotonic()
    def visit(box,level):
        nonlocal tested
        tested+=1
        v=check(tables,box)
        if v is not None:ok[level]+=1;return True
        if level==8:return False
        axis=[4,0,1,3,2,5,4,0][level]
        X=box[axis]
        mid=X.mid()
        return all(visit(box[:axis]+[end.union(mid)]+box[axis+1:],level+1) for end in (X.lower(),X.upper()))
    with stage('interval-replay',size=size,total=len(todo)):
        for n,idx in enumerate(todo,1):
            box=[cell(i,m,j) for j,(i,m) in enumerate(zip(idx,counts))]
            if not visit(box,0):miss.append(idx)
            if n%64==0 or monotonic()-last>5:
                emit('corner',completed=n,total=len(todo),tested=tested,open=len(miss),verified=dict(ok));last=monotonic()
    report=dict(size=size,domain=[[str(i),str(j)] for i,j in domain],grid=counts,tested=tested,passed_by_depth=ok,open=miss,reversed_cubic_rejected=True,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),generator=hashlib.sha256(Path(__file__).with_name('common_corner_profile.py').read_bytes()).hexdigest(),python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__,precision=ctx.prec)
    return report
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    size=int(sys.argv[1]);result=run(size)
    out=ROOT/('experiments/output' if result['open'] else 'certificates')/f'common-corner-{size}-v1.json'
    assert not out.exists()
    out.write_text(json.dumps(result,indent=2));print(json.dumps(dict(open=len(result['open']),tested=result['tested'])))
