"""Resume the exact common search and re-use its prefix."""
from common_extended_axis import *
def run():
    parent=ROOT/'experiments/output/common-extended-a.json'
    info=json.loads(parent.read_text())
    assert info['source']==hashlib.sha256(Path(__file__).with_name('common_extended_axis.py').read_bytes()).hexdigest()
    dest=ROOT/'experiments/output/common-extended-b.json';assert not dest.exists()
    with stage('tables'):data=[list(map(bern,row)) for row in models()]
    def box(p):
        X=initial()
        for j,bit in enumerate(p):X=children(X,split(p[:j]))[int(bit)]
        return X
    todo=[(p,box(p)) for p in info['queue']];rows=info['rows'];pending=info['pending'];n=0;last=monotonic()
    def save():
        state=dict(extra=n,queued=len(todo),pending=len(pending),counts=dict(Counter(rows.values())))
        emit('extended',**state)
        tmp=dest.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,rows=rows,pending=pending,queue=[p for p,X in todo],source=info['source'],parent=hashlib.sha256(parent.read_bytes()).hexdigest())))
        for i in range(20):
            try:os.replace(tmp,dest);return state
            except PermissionError:
                if i==19:raise
                sleep(.25)
    with stage('continued',depth=44,budget=240000):
        while todo and n<240000:
            p,X=todo.pop();n+=1
            why=cut(data,X)
            if why:rows[p]=why
            elif len(p)>=44:pending.append(p)
            else:
                left,right=children(X,split(p));todo.extend([(p+'1',right),(p+'0',left)])
            if n%10000==0 or monotonic()-last>6:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
