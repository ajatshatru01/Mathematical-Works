"""Independent physical chamber replay of any completed prefix, with atomic progress."""
from audit_diagonal_band import *
from time import monotonic,sleep
import os
import common_shape_physical as ph
import verify_physical_diagonal as vd
from audit_common_low import fraction_box
ctx.prec=256
def scale_identity():
    x,t,b,q=ph.a,ph.t,ph.b,ph.q
    j,u=sp.symbols('j u')
    f=ph.chamber_loss(1-q,x,-t,b,'++-+')/q
    sub={b:x*j*(1-u),t:x*j}
    L=q*j*j*u**3/3
    eq=x*(1+j*(2*(1-u)/q-1+(1-q)*u**2)+L)-1+L
    neg=2*(1-x)/3-x*j*(1-u-q/2)-q*(2+x)*j**3*u**4/12
    assert sp.cancel(f.diff(b).subs(sub)-eq)==0
    assert sp.cancel(f.diff(x).subs(sub)+neg)==0
    assert sp.cancel(f.diff(x).subs(sub)-neg)!=0
def direct_bounds(X):
    S,D,H,K=X;q=1-S
    def T(x,h):
        v=q*q*h**3/(3*x*x)
        if not q-v>0:raise ph.Wide
        return (q*x+1+S-2*h+S*q*h*h+x*v)/(q-v)
    inv=ph.meet(T(1/D,H),T(D,D*K))*D
    if not inv>0:raise ph.Wide
    A=1/inv;C=A*D**2
    def signal(x,j,U):
        return 2*(1-x)/3-x*j*(1-U-q/2)-q*(2+x)*j**3*U**4/12
    p=signal(A,D,H);r=D**2*signal(C,1/D,D*K)
    if p<0 or r<0:raise ph.Empty
    W=arb(0).union(arb(1))
    if p+r>0:W=ph.meet(ph.meet(W,p/(p+r)),1-r/(p+r))
    return [q,D,A,W]
outdir=ROOT/'experiments/output'
def digest(rows):
    return hashlib.sha256(json.dumps(list(rows.items())).encode()).hexdigest()
def replay(name,log=None,save=True):
    file=outdir/f'intermediate-{name}.json'
    data=json.loads(file.read_text());tag=data['tag']
    assert tag in ('common','mixed')
    dest=outdir/f'validated-{name}.json'
    assert not save or not dest.exists()
    with stage('physical-models',chart=tag):
        f,g=map(models,('strong',tag))
        a,b=map(differentiated,('strong',tag))
        if any(v.startswith('direct-') for v in data['rows'].values()):
            scale_identity()
            old=vd.compile1
            try:
                vd.compile1=ph.laurent
                table=vd.rebuild(False)
            finally:vd.compile1=old
    counts=Counter();done=0;last=monotonic();seen={}
    def check(p,reason,depth=0):
        if reason.startswith('direct-'):
            try:
                X=fraction_box(p)
                why=ph.cut((table,table),direct_bounds(X),False)
                if why:counts['direct-'+why]+=1;return
            except ph.Empty:counts['direct-infeasible']+=1;return
            except ph.Wide:pass
        u=tuple(p[j::4] for j in (1,0,2,3))
        try:
            if reason=='paired' or reason.startswith('diagonal'):
                try:counts[prove(a,b,u,tag)]+=1;return
                except Loose:pass
            counts[cross_decide(f,g,tag,u)]+=1
        except Empty:counts['infeasible']+=1
        except Loose:
            assert depth<16,p
            for bit in '01':check(p+bit,reason,depth+1)
    def checkpoint(finished=False):
        state=dict(completed=done,available=len(data['rows']),counts=counts,finished=finished)
        emit('independent-replay',**state)
        info=dict(**state,chart=tag,digest=digest(seen),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__,precision=ctx.prec)
        if save:
            tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(info,indent=2))
            for i in range(30):
                try:os.replace(tmp,dest);break
                except PermissionError:
                    if i==29:raise
                    sleep(.3)
        return info
    with stage('physical-replay',chart=tag):
        while True:
            assert list(data['rows'].items())[:done]==list(seen.items())
            for p,v in list(data['rows'].items())[done:]:
                check(p,v);seen[p]=v;done+=1
                if done%500==0 or monotonic()-last>7:checkpoint();last=monotonic()
            if not log or (outdir/log/'completion.json').exists():
                update=json.loads(file.read_text())
                if update['rows']==seen:break
                data=update;continue
            if monotonic()-last>8:checkpoint();last=monotonic()
            sleep(2)
            data=json.loads(file.read_text())
        return checkpoint(True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    print(json.dumps(replay(*sys.argv[1:])))
