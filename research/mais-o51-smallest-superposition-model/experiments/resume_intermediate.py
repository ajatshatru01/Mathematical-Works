"""Refine a complete band, preserving budget and depth frontier and all input hashes."""
from diagonal_cubic import *
from time import sleep
from singular_band_search import active
def run(tag,lo,hi,depth,budget,name):
    out=ROOT_OUT/f'intermediate-{name}r.json'
    assert not out.exists() and 0<lo<hi<=32
    with stage('load-partition',chart=tag):
        if tag=='common':
            todo,sha=roots(tag,lo,hi)
        else:
            src=ROOT_OUT/f'mixed-fast-{name}.json'
            z=json.loads(src.read_text());assert not z['queue'] and z['done']==len(z['roots'])
            todo=sorted(z['pending']);sha=hashlib.sha256(src.read_bytes()).hexdigest()
        cheap={s:jet(s) for s in ('strong',tag)}
        fs={s:build(s) for s in ('strong',tag)}
        controls(fs,tag,paired)
        if tag=='common':diag=[gradients(t) for t in ('strong',tag)]
    rows={};pending=[];queue=[];done=n=0;last=monotonic()
    prev=json.loads((ROOT_OUT/f'intermediate-{name}.json').read_text())
    assert (prev['tag'],prev['lo'],prev['hi'],prev['parent'],prev['roots'])==(tag,lo,hi,sha,todo)
    rows=prev['rows'];pending=prev['pending'];queue=prev['queue']
    done=prev['state']['completed'];n=prev['state']['visited']
    emit('resume',previous=name,done=done,queue=len(queue),kept=len(rows))
    def save():
        state=dict(completed=done,total=len(todo),visited=n,open=len(pending),queued=len(queue),counts=dict(Counter(rows.values())))
        emit('intermediate',**state)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(state=state,tag=tag,lo=lo,hi=hi,roots=todo,rows=rows,pending=pending,queue=queue,parent=sha,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        for retry in range(100):
            try:os.replace(tmp,out);break
            except PermissionError:
                if retry==99:raise
                sleep(.05)
        return state
    with stage('band-cover',chart=tag,lo=lo,hi=hi,depth=depth,budget=budget):
        save()
        for root in todo[done:]:
            if not queue:queue=[root]
            while queue and n<budget:
                p=queue.pop();n+=1;axes=box(p)
                why=test_box(cheap,tag,axes)
                if why in ('wide','retain') and len(p)>=(29 if tag=='common' else 35):
                    why=paired(fs,tag,axes)
                if why in ('wide','retain') and tag=='common' and len(p)%4==0 and len(p)>=32 and '0' not in p[::4]:
                    try:
                        v=diagonal(diag,p)
                        if v<0:why='diagonal-'
                        if v>0:why='diagonal+'
                    except Wide:pass
                if why not in ('wide','retain'):rows[p]=why
                elif len(p)>=depth:pending.append(p)
                else:queue.extend((p+'1',p+'0'))
                if n%500==0 or monotonic()-last>6:save();last=monotonic()
            if queue:break
            done+=1
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],*map(int,sys.argv[2:6]),sys.argv[6])
