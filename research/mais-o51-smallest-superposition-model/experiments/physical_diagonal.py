"""Straight-signal Taylor exclusions with compactified importance and scaled biases."""
from common_corner_profile import *
from collections import Counter
from time import monotonic
from fractions import Fraction as F
import os
ctx.prec=192
d,y,z,u,v=sp.symbols('d y z u v')
def formulas(mixed,alternate=False):
    if alternate:
        P=((a+b)**4-b**4-(0 if mixed else (a+b-t)**4))/(12*a*t)
        f=(1-q)*((1-a)**2/3+(a-1)*b+b**2/q+b**3/(3*t))+q*(sp.Rational(1,3)+P-P.diff(a))
    else:f=chamber_loss(1-q,a,-t,b,'++--' if mixed else '++-+')/q
    g=sp.cancel((f.subs(b,q*z)-(1-a)**2/3)/q).expand()
    def D(G,j):
        return [lambda:G.diff(a)+G.diff(t)*t/(2*a),lambda:G.diff(t)*a/(2*t),lambda:G.diff(z)][j]().expand()
    out={'g':g}
    for j in range(3):
        out[str(j)]=D(g,j)
        for i in range(j,3):out[str(j)+str(i)]=D(D(g,j),i)
    G=g
    for n in range(1,5):
        G=(u*D(G,0)+v*D(G,1)+B*D(G,2)).expand()
        if n>=3:out['D'+str(n)]=G
    return {key:sp.cancel(G.subs(t,a*d)) for key,G in out.items()}
def compile1(f):
    args=[u,v,B,q,z,d,a]
    def rec(items):
        if not items[0][0]:return str(int(items[0][1]))
        groups={}
        for e,c in items:groups.setdefault(e[0],[]).append((e[1:],c))
        s=rec(groups[max(groups)])
        for i in range(max(groups)-1,-1,-1):
            s='('+s+'*X[%d]'%(len(args)-len(items[0][0]))+('+'+rec(groups[i]) if i in groups else '')+')'
        return s
    n,b0=[rec(sp.Poly(g,*args,domain=sp.ZZ).terms()) for g in sp.fraction(f)]
    return eval('lambda X: ('+n+')/('+b0+'*arb(1))',{'arb':arb})
def table(mixed):return {k:compile1(g) for k,g in formulas(mixed).items()}
class Empty(Exception):pass
class Wide(Exception):pass
def meet(x,y):
    if not x.overlaps(y):raise Empty()
    return x.intersection(y)
def cut(fs,X,mixed):
    Q,D,A,W=X;C=A*D**2;T=A*D
    if A*(1-Q)>1:return 'size'
    if A<1 and (1-A)**2+(1-C)**2>1:return 'axis'
    def scalar(f,x,j,weak):
        Z=bounds(0,1)/(2*(1-Q)**2)
        if x<1:Z=meet(Z,((1-x)/2).lower().union(Z.upper()) if (1-x)/2<=Z.upper() else Z)
        def val(k0):return f[k0]([0,0,0,Q,Z,j,x])
        for _ in range(3):
            if not val('2').contains(0):raise Empty
            bb=val('22')
            if not bb>0:raise Wide
            Z=meet(Z,Z.mid()-f['2']([0,0,0,Q,Z.mid(),j,x])/bb)
        if Q*Z>T:raise Empty
        if weak and (Q*Z>T-C if mixed else Q*Z<T-C):raise Empty
        l,m,bb=val('02'),val('12'),val('22')
        if not bb>0:raise Wide
        def moment(n,U,V):return f['D'+str(n)]([U,V,-(l*U+m*V)/bb,Q,Z,j,x])
        return [(x-1)*2/3+Q*val('0'),Q*val('1'),arb(2)/3+Q*(val('00')-l*l/bb),Q*(val('01')-l*m/bb),Q*(val('11')-m*m/bb),moment,(1-x)**2/3+Q*val('g')]
    try:
        s=scalar(fs[0],A,D,False);w0=scalar(fs[1],C,1/D,True)
        P=D**2*s[1]-s[0];R=w0[1]-w0[0]*D**2
        if not (P+R).contains(0):W=meet(W,P/(P+R))
    except Empty:return 'stationarity'
    except Wide:return None
    V=1-W
    if V*s[6]+W*w0[6]>(arb(1)/3-Q/4)*min(V.upper(),W.upper()):return 'value'
    Fa=V*s[0]+W*w0[1];Fc=V*s[1]+W*w0[0]
    if Fa>0 or Fc>0 or not (Fa-D**2*Fc).contains(0):return 'gradient'
    aa=V*s[2]+W*w0[4];cc=V*s[4]+W*w0[2]
    ac=V*s[3]+W*w0[3]-meet(Fa/D**2,Fc)/A
    if aa<0 or cc<0 or not (aa*cc-ac**2).contains(0):return 'fold'
    if aa>0:U,Y=-ac/aa,arb(1)
    elif cc>0:U,Y=arb(1),-ac/cc
    else:return None
    def mom(n):return V*s[5](n,U,Y)+W*w0[5](n,Y,U)
    if not mom(3).contains(0):return 'third'
    if mom(4)<0:return 'fourth'
def root(mixed):
    return [bounds(0,'1/16'),bounds('31/32',1),bounds('29/100','16/15'),bounds(0,1)]
def halves(X,i):
    x=X[i]
    return [X[:i]+[e.union(x.mid())]+X[i+1:] for e in (x.lower(),x.upper())]
def split(p):return [2,3,2,3,2,0,3,2,0,3,1,2,3,0,1][len(p)%15]
def search(name,mixed,depth,budget):
    out=ROOT/f'experiments/output/physical-{name}.json';assert not out.exists()
    with stage('physical-tables'):fs=[table(False),table(mixed)]
    rows={};pending=[];todo=[('',root(mixed))];last=monotonic();n=0
    def save():
        state=dict(visited=n,queued=len(todo),open=len(pending),passed=len(rows),counts=dict(Counter(rows.values())))
        emit('physical',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,rows=rows,pending=pending,queue=[p for p,X in todo],source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out);return state
    with stage('physical-search',depth=depth,budget=budget):
        while todo and n<budget:
            p,X=todo.pop();n+=1
            try:why=cut(fs,X,mixed)
            except Empty:why='gradient'
            if why:rows[p]=why
            elif len(p)>=depth:pending.append(p)
            else:
                l,r=halves(X,split(p));todo.extend([(p+'1',r),(p+'0',l)])
            if n%5000==0 or monotonic()-last>5:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search(sys.argv[1],bool(int(sys.argv[2])),int(sys.argv[3]),int(sys.argv[4]))
