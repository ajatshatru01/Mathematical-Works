"""Straight signal tests localized by the two stationary bias scales."""
from contract_physical import *
from fractions import Fraction
def decode(p):
    return [bounds(str(Fraction(int(x,2),2**len(x))),str(Fraction(int(x,2)+1,2**len(x)))) for x in (p[1::4],p[::4],p[2::4],p[3::4])]
def locate(X):
    S,D,H,K=X;Q=1-S
    def scale(j,U):
        L=Q*j**2*U**3/3
        return (1+j*(2*(1-U)/Q-1+S*U**2)+L)/(1-L)
    inv=meet(scale(D,H),D**2*scale(1/D,D*K))
    if not inv>0:raise Wide
    A=1/inv;C=A*D**2
    def signal(x,j,U):
        return 2*(1-x)/3-x*j*(1-U-Q/2)-Q*(2+x)*j**3*U**4/12
    p=signal(A,D,H);r0=D**2*signal(C,1/D,D*K)
    if p<0 or r0<0:raise Empty
    W=bounds(0,1)
    if p+r0>0:
        W=meet(W,p/(p+r0))
        W=meet(W,1-r0/(p+r0))
    return [Q,D,A,W]
def test(fs,p):
    try:return cut(fs,locate(decode(p)),False)
    except Empty:return 'inconsistent'
    except Wide:return None
def run(lo,hi,name,limit):
    parent=ROOT/'certificates/intermediate-frontier-v5.json'
    paths=sorted(p for p in json.loads(parent.read_text())['common'] if int(p[::4],2)>=16 and lo<=int(p[1::4],2)<hi)
    out=ROOT/f'experiments/output/shape-physical-{name}.json';assert not out.exists() and paths
    with stage('laurent'):
        f={key:laurent(g) for key,g in formulas(False).items()};fs=(f,f)
    rows={};pending=[];n=0;last=monotonic();todo=list(reversed(paths))
    def save():
        state=dict(visited=n,queued=len(todo),open=len(pending),passed=len(rows),counts=dict(Counter(rows.values())),roots=len(paths),remaining_roots=len(set(p[:20] for p in todo)))
        emit('shape',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,lo=lo,hi=hi,rows=rows,pending=pending,queue=todo,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        for i in range(30):
            try:os.replace(tmp,out);return state
            except PermissionError:
                if i==29:raise
                sleep(.3)
    with stage('shape-cover',total=len(paths),limit=limit):
        while todo and n<limit:
            p=todo.pop();n+=1
            why=test(fs,p)
            if why:rows[p]=why
            elif len(p)>=48:pending.append(p)
            else:todo.extend([p+'1',p+'0'])
            if n%5000==0 or monotonic()-last>6:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
