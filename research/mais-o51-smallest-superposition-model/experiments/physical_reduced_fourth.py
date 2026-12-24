"""Profile quartic in a,c and scaled biases with a nullity-one Schur test."""
from common_shape_physical import *
def tables():
    f=formulas(False)
    for sym in (u,v,B):f[str(sym)]=sp.cancel(f['D3'].diff(sym)/3)
    return {k:laurent(g) for k,g in f.items()}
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
        def moment(n,U,V):
            vars0=[U,V,-(l*U+m*V)/bb,Q,Z,j,x]
            if n in (3,4):return f['D'+str(n)](vars0)
            b1=f['B'](vars0)
            return (f['v' if weak else 'u'](vars0)-(m if weak else l)*b1/bb,b1*b1/bb)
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
    fourth=mom(4)
    if fourth<0:return 'fourth'
    if aa>0:
        m1,n1=s[5](0,U,Y);m2,n2=w0[5](0,Y,U)
        if fourth-3*(V*n1+W*n2+Q*(V*m1+W*m2)**2/aa)<0:return 'reduced'

def decide(f,p):
    try:return cut((f,f),locate(decode(p)),False)
    except Empty:return 'empty'
    except Wide:return None
def probe(name):
    with stage('reduced-model'):f=tables()
    src=ROOT/f'experiments/output/intermediate-{name}.json'
    rows=json.loads(src.read_text())['pending']
    assert rows
    with stage('test',total=len(rows)):
        for shift in [0,4,8,12,16]:
            paths=sorted(set(p[:len(p)-shift] for p in rows))
            cnt=Counter(decide(f,p) for p in paths)
            print(shift,len(paths),cnt,flush=True)
            emit('reduction',shift=shift,completed=len(paths),remaining=cnt[None])
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    probe(sys.argv[1])
