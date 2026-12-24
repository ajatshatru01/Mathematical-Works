"""Carry every unfinished branch of m24 into a fresh bounded search."""
from paired_cubic import *
from audit_signal_free import models,cross_decide,Empty,Loose
def run(name,budget,limit):
    src=ROOT_OUT/'mixed-tail-m24.json';prev=json.loads(src.read_text())
    todo=prev['pending']+prev['queue']+prev['roots'][prev['done']+bool(prev['queue']):]
    out=ROOT_OUT/f'mixed-tail-{name}.json';assert not out.exists()
    with stage('prepare-restart',roots=len(todo)):
        f=models('strong');g=models('mixed')
        fs={tag:build(tag) for tag in ('strong','mixed')}
        controls(fs,'mixed',paired)
    rows=dict(prev['rows']);pending=[];queue=[];done=n=0;last=monotonic()
    def save():
        state=dict(completed=done,total=len(todo),visited=n,open=len(pending),queue_size=len(queue),counts=dict(Counter(rows.values())))
        emit('mixed-restart',**state)
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,pending=pending,roots=todo,queue=queue,done=done,parent=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out);return state
    with stage('mixed-refinement',depth=limit,budget=budget):
        for root in todo:
            queue=[root]
            while queue and n<budget:
                p=queue.pop();n+=1
                try:why=cross_decide(f,g,'mixed',tuple(p[i::4] for i in (1,0,2,3)))
                except Empty:why='infeasible'
                except Loose:
                    why=paired(fs,'mixed',box(p)) if len(p)>=35 else 'retain'
                if why not in ('wide','retain'):rows[p]=why
                elif len(p)>=limit:pending.append(p)
                else:queue.extend((p+'1',p+'0'))
                if n%750==0 or monotonic()-last>7:save();last=monotonic()
            if queue:break
            done+=1
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
