"""Contract the penalty and both stationarity equations at a singularity."""
from physical_diagonal import *
from time import sleep
def laurent(f):
    args=[u,v,B,q,z,d,a]
    terms=[]
    for term in f.expand().as_ordered_terms():
        powers=term.as_powers_dict()
        e=tuple(int(powers[x]) for x in args)
        c=sp.cancel(term/sp.prod(x**n for x,n in zip(args,e)))
        assert c.is_Rational
        terms.append((e,c))
    scale=sp.ilcm(1,1,*(int(c.q) for _,c in terms))
    def rec(entries,j):
        if j==len(args):return str(sum(int(c*scale) for _,c in entries))
        groups={}
        for e,c in entries:groups.setdefault(e[j],[]).append((e,c))
        l0=min(groups);s0=rec(groups[max(groups)],j+1)
        for i in range(max(groups)-1,l0-1,-1):s0='('+s0+'*X[%d]'%j+('+'+rec(groups[i],j+1) if i in groups else '')+')'
        if l0:s0='('+s0+('*' if l0>0 else '/')+'(X[%d]**%d))'%(j,abs(l0))
        return s0
    code=rec(terms,0)
    return eval('lambda X: ('+code+')/arb('+str(scale)+')',{'arb':arb})
def cut(fs,X,mixed,depth=0):
    Q,D,A,W=X;
    if mixed and Q*(1+D)>2*D:return 'ratio'
    if not mixed and Q*(4-D)>8*D:return 'ratio'
    if A<1 and A*D**2<1 and (1-A)**2+(1-A*D**2)**2>1:return 'axis'
    C=A*D**2;T=A*D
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
        g0=Q*val('0')
        return [(x-1)*2/3+g0,Q*val('1'),arb(2)/3+Q*(val('00')-l*l/bb),Q*(val('01')-l*m/bb),Q*(val('11')-m*m/bb),moment,(1-x)**2/3+Q*val('g'),g0]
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
    if aa>0 and cc>0:
        g=V*s[3]+W*w0[3]
        prod=(aa*cc)
        if prod>0:
            val=prod.sqrt()
            if ac>0 or -val<g:ac=meet(ac,val)
            elif ac<0:ac=meet(ac,-val)
        lam=ac-g
        if lam<0:return 'penalty'
        alpha=2*V/3;beta=2*W/3
        if alpha+lam*D**2>0:A=meet(A,(alpha-V*s[7]-W*w0[1])/(alpha+lam*D**2))
        if beta*D**2+lam>0:A=meet(A,(beta-V*s[1]-W*w0[7])/(beta*D**2+lam))
        if V*s[6]+W*w0[6]+lam*A**2*D**2>(arb(1)/3-Q/4)*min(V.upper(),W.upper()):return 'axis-full'
        if depth==0 and A.rad()*2<X[2].rad():return cut(fs,[Q,D,A,W],mixed,1)
    if aa>0:U,Y=-ac/aa,arb(1)
    elif cc>0:U,Y=arb(1),-ac/cc
    else:return None
    def mom(n):return V*s[5](n,U,Y)+W*w0[5](n,Y,U)
    if not mom(3).contains(0):return 'third'
    if mom(4)<0:return 'fourth'
def panel(lo,hi,top):
    assert 0<lo<hi<=32 and 1<=top<=18
    return [bounds(0,f'{top}/32'),bounds(f'{lo}/32',f'{hi}/32'),bounds('29/100',f'32/{32-top}'),bounds(0,1)]
def axis(p):
    return [1,2,3,1,3,2,1,0,3,2,1,0,3,2,1,0][len(p)%16]
def search(name,mixed,lo,hi,top,budget):
    out=ROOT/f'experiments/output/contract-{name}.json';assert not out.exists()
    with stage('tables',mixed=mixed):
        fs=[{k:laurent(g) for k,g in formulas(m).items()} for m in (False,mixed)]
    rows={};pending=[];todo=[('',panel(lo,hi,top))];last=monotonic();n=0
    def save():
        state=dict(visited=n,queued=len(todo),open=len(pending),passed=len(rows),counts=dict(Counter(rows.values())))
        emit('physical',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,domain=[mixed,lo,hi,top],rows=rows,pending=pending,queue=[p for p,X in todo],source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        for i in range(30):
            try:os.replace(tmp,out);return state
            except PermissionError:
                if i==29:raise
                sleep(.3)
    with stage('contract',budget=budget,lo=lo,hi=hi,top=top):
        while todo and n<budget:
            p,X=todo.pop();n+=1
            try:why=cut(fs,X,mixed)
            except Empty:why='empty'
            if why:rows[p]=why
            elif len(p)>=60:pending.append(p)
            else:
                l0,r0=halves(X,axis(p));todo.extend([(p+'1',r0),(p+'0',l0)])
            if n%5000==0 or monotonic()-last>6:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search(sys.argv[1],bool(int(sys.argv[2])),*map(int,sys.argv[3:]))
