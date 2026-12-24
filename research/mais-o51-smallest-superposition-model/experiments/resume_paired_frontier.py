"""Bounded paired checks from the verified sparse-join frontier, with resumable paths."""
from diagonal_cubic import *
from time import sleep
def run(previous,name,budget,depth):
    file=ROOT_OUT/f'intermediate-{previous}.json'
    z=json.loads(file.read_text());lo,hi,side=z['lo'],z['hi'],z['side']
    parent=ROOT/'certificates/intermediate-frontier-v5.json'
    roots0=[p for p in json.loads(parent.read_text())['common'] if lo<=int(p[1::4],2)<hi and (int(p[::4],2)<16)==(side=='low')]
    assert side in ('high','low') and roots0
    out=ROOT_OUT/f'intermediate-{name}.json';assert not out.exists()
    with stage('models'):
        cheap={s:jet(s) for s in ('strong','common')}
        fs={s:build(s) for s in ('strong','common')}
        diag=[gradients(t) for t in ('strong','common')]
    assert z['roots']==roots0 and not z['pending']
    todo=z['queue'];rows=z['rows'];pending=[];n=0;last=monotonic()
    def save():
        state=dict(visited=n,queued=len(todo),open=len(pending),passed=len(rows),counts=dict(Counter(rows.values())),roots=len(roots0),remaining=len(set(p[:20] for p in todo)))
        emit('paired-progress',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,tag='common',lo=lo,hi=hi,side=side,roots=roots0,parent=hashlib.sha256(parent.read_bytes()).hexdigest(),rows=rows,pending=pending,queue=todo,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        for i in range(30):
            try:os.replace(tmp,out);return state
            except PermissionError:
                if i==29:raise
                sleep(.25)
    with stage('shape-cover',total=len(roots0),budget=budget,depth=depth):
        while todo and n<budget:
            p=todo.pop();n+=1;axes=box(p)
            why=test_box(cheap,'common',axes)
            if why in ('wide','retain') and len(p)>=26:why=paired(fs,'common',axes)
            if why in ('wide','retain') and len(p)%4==0 and len(p)>=28 and '0' not in p[::4]:
                try:
                    m=diagonal(diag,p)
                    if m<0:why='diagonal-'
                    if m>0:why='diagonal+'
                except Wide:pass
            if why not in ('wide','retain'):rows[p]=why
            elif len(p)>=depth:pending.append(p)
            else:todo.extend([p+'1',p+'0'])
            if n%4000==0 or monotonic()-last>7:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
