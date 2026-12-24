"""Split a closed strip at named roots, persist the frontier and completed proofs."""
from contract_physical import *
def strips(mixed):
    if mixed:return [(1,5,i,j) for i,j in [(4,8),(8,16),(16,24),(24,28),(28,30)]]
    return [(4,6,28,32)]
def start(domain):
    q0,q1,dl,dr=domain
    X=panel(dl,dr,q1);X[0]=bounds(f'{q0}/32',f'{q1}/32')
    return X
def go(mixed,index,name,limit):
    domain=strips(mixed)[index]
    out=ROOT/f'experiments/output/strip-physical-{name}.json';assert not out.exists()
    with stage('models',mixed=mixed,domain=domain):
        fs=[{k:laurent(g) for k,g in formulas(m).items()} for m in (False,mixed)]
    rows={};pending=[];todo=[('',start(domain))];n=0;last=monotonic()
    def save():
        state=dict(visited=n,queued=len(todo),open=len(pending),passed=len(rows),counts=dict(Counter(rows.values())))
        emit('cover',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,mixed=mixed,domain=domain,rows=rows,pending=pending,queue=[p for p,X in todo],source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        for i in range(30):
            try:os.replace(tmp,out);return state
            except PermissionError:
                if i==29:raise
                emit('retry',attempt=i+1);sleep(.25)
    with stage('interval-cover',domain=domain,budget=limit):
        while todo and n<limit:
            p,X=todo.pop();n+=1
            try:why=cut(fs,X,mixed)
            except Empty:why='empty'
            if why:rows[p]=why
            elif len(p)>=56:pending.append(p)
            else:
                left,right=halves(X,axis(p));todo.extend([(p+'1',right),(p+'0',left)])
            if n%10000==0 or monotonic()-last>8:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    go(bool(int(sys.argv[1])),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
