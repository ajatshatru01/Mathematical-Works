"""Refine the low-S radial survivor partition, never discard a cutoff box."""
from ordinary_implicit_chart import *
from replay_affine_exact_cover import accounting
def task(depth,limit,path):
    with stage('parent'):
        src=ROOT/'certificates/interior-transverse-regularity-v1.json'
        data=json.loads(src.read_text())['common']
        accounting([dict(path=p) for p in data['low']],data['high'])
        todo=[p for p,v in data['low'].items() if not int(p[1::4] or '0',2) and v in ('positive-radial','nonzero-cross')]
        assert len(todo)==76 and all(len(p)==20 for p in todo)
        fs={k:prepare(k) for k in ('strong','common')}
        controls(fs,'common',test)
    with stage('common-low',roots=len(todo)):
        queue=sorted(todo,reverse=True);rows={};n=0
        def save():
            counts=dict(Counter(rows.values()))
            emit('low-progress',visited=n,queued=len(queue),counts=counts)
            temp=path.with_suffix('.tmp')
            temp.write_text(json.dumps(dict(rows=rows,queue=queue,counts=counts,roots=todo,parent=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
            os.replace(temp,path)
        while queue and n<limit:
            p=queue.pop();n+=1
            box=tuple((int(p[i::4],2),len(p[i::4])) for i in (1,0,2,3))
            why=test(fs,'common',box)
            if why in ('retain','wide') and len(p)<20+depth:
                queue.extend((p+'1',p+'0'))
            else:rows[p]=why
            if n%200==0:save()
        for root in todo:
            accounting([dict(path=p[20:]) for p in rows if p.startswith(root)],[p[20:] for p in queue if p.startswith(root)])
        save();print(n,Counter(rows.values()),len(queue),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT_OUT/f'ordinary-common-low-{sys.argv[3]}.json';assert not out.exists()
    task(int(sys.argv[1]),int(sys.argv[2]),out)
