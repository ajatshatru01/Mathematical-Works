"""Contract the common bias equations and stationary ratio before the transverse test."""
from audit_common_corner_profile import *
import os
from time import sleep
ctx.prec=192
def models(alt=False):
    result=[]
    for weak in [False,True]:
        x=t*t/a if weak else a
        if alt:
            f=(sp.Rational(1,3)-q/4)*((1-x)**2+t*t)+(b-q*(1-x+t)/2)**2/q-(1-q)*(t-b)**3/(3*t)-q*(1+x)*(t-b)**4/(12*x*x*t)
        else:f=chamber_loss(1-q,x,-t,b,'++-+')/q
        def sub(g):return sp.cancel(g.subs({b:t-t*t*k if weak else t*t*h,q:t*r}))
        slope=sp.cancel(sub(f.diff(a))-(0 if weak else 2*(a-1)/3))
        ratio=sp.cancel(slope/t**2)
        bias=sp.cancel(sub(f.diff(b))*r if weak else (sub(f.diff(b))-(a-1))/t)
        assert not sp.denom(ratio).subs(t,0)==0 and not sp.denom(bias).subs(t,0)==0
        row=(independent if alt else build)(weak)+[ratio,bias,sp.cancel(bias.diff(r if weak else h))]
        result.append(row)
    return result
def initial():
    return [bounds(0,'31/184'),bounds('79/100','31/23'),bounds('19/20','27/10'),bounds(0,4),bounds(0,'100/79'),bounds(0,'21/20')]
class Empty(Exception):pass
def cut(data,X):
    v=X.copy()
    def meet(i,val):
        if not v[i].overlaps(val):raise Empty
        v[i]=v[i].intersection(val)
    s,f=data
    try:
        for _ in range(3):
            T,C,R,H,K,W=v
            if T>C/8 or T*R>arb('8/31') or K*C>1 or W<T*R*C/16 or R*(4*C-T)>8:return 'domain'
            Z=-3*(s[6](v)+W*f[6](v))/2
            meet(1,1+T*T*Z)
            for j,row in [(2,f),(3,s)]:
                m=v[j].mid()
                value=row[7](v[:j]+[m]+v[j+1:])+(T*Z if j==3 else 0)
                slope=row[8](v)
                if not slope.contains(0):meet(j,m-value/slope)
        if check([s[:6],f[:6]],v):return 'cubic'
    except Empty:return 'stationarity'
def split(p):return [0,4,0,4,5,2,0,4,5,2,1,3][len(p)%12]
def children(X,i):
    x=X[i];return [X[:i]+[e.union(x.mid())]+X[i+1:] for e in (x.lower(),x.upper())]
def search():
    dest=ROOT/'experiments/output/common-extended-a.json';assert not dest.exists()
    with stage('tables'):data=[list(map(bern,row)) for row in models()]
    todo=[('',initial())];rows={};pending=[];n=0;last=monotonic()
    def save():
        state=dict(visited=n,queued=len(todo),pending=len(pending),counts=dict(Counter(rows.values())))
        emit('extended',**state)
        tmp=dest.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,rows=rows,pending=pending,queue=[p for p,X in todo],source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        for i in range(20):
            try:os.replace(tmp,dest);return state
            except PermissionError:
                if i==19:raise
                sleep(.25)
    with stage('extended-cubic',depth=40,budget=60000):
        while todo and n<60000:
            p,X=todo.pop();n+=1
            why=cut(data,X)
            if why:rows[p]=why
            elif len(p)>=40:pending.append(p)
            else:
                left,right=children(X,split(p));todo.extend([(p+'1',right),(p+'0',left)])
            if n%2000==0 or monotonic()-last>6:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search()
