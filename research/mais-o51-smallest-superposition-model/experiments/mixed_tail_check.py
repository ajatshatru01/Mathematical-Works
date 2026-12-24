"""Fresh scalar proof of each mixed frontier cell, keeping undecided descendants."""
from audit_signal_free import *
from time import monotonic
import os
def run(code,limit,depth):
    src=ROOT/f'experiments/output/mixed-fast-{code}.json'
    proposal=json.loads(src.read_text());todo=sorted(proposal['pending'])
    assert not proposal['queue'] and proposal['done']==len(proposal['roots'])
    out=ROOT/f'experiments/output/mixed-tail-{code}.json';assert not out.exists()
    with stage('moments'):
        f=models('strong');g=models('mixed')
    rows={};pending=[];queue=[];done=n=0;last=monotonic()
    def save():
        summary=dict(completed=done,total=len(todo),nodes=n,open=len(pending),queued=len(queue),counts=dict(Counter(rows.values())))
        emit('tail-progress',**summary)
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(parent=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),roots=todo,rows=rows,pending=pending,queue=queue,done=done)))
        os.replace(tmp,out);return summary
    with stage('mixed-tail',total=len(todo),limit=limit,depth=depth):
        for root in todo:
            queue=[root]
            while queue and n<limit:
                p=queue.pop();n+=1
                try:rows[p]=cross_decide(f,g,'mixed',tuple(p[i::4] for i in (1,0,2,3)))
                except Empty:rows[p]='infeasible'
                except Loose:
                    if len(p)>=depth:pending.append(p)
                    else:queue.extend((p+'1',p+'0'))
                if n%500==0 or monotonic()-last>8:save();last=monotonic()
            if queue:break
            done+=1
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
