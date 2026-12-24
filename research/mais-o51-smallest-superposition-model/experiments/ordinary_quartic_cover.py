"""Cover the low common corner using the parabolic perturbation."""
from ordinary_common_square import *
from replay_affine_exact_cover import accounting
def run():
    src=ROOT_OUT/'ordinary-common-low-p2.json'
    parent=json.loads(src.read_text());assert not parent['queue']
    paths=[p for p,v in parent['rows'].items() if v=='retain'];assert len(paths)==267
    queue=paths.copy();rows={};n=0
    def save():
        counts=Counter(rows.values())
        emit('quartic-progress',visited=n,queued=len(queue),counts=dict(counts))
        tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,queue=queue,parent=hashlib.sha256(src.read_bytes()).hexdigest(),counts=counts)))
        os.replace(tmp,target)
    while queue and n<20000:
        p=queue.pop();n+=1
        box=tuple((int(p[i::4],2),len(p[i::4])) for i in (1,0,2,3))
        val=fourth(box)
        if val=='bias' if isinstance(val,str) else val<0:
            rows[p]='bias' if isinstance(val,str) else 'quartic'
        elif len(p)>=40:rows[p]='retain'
        else:queue.extend((p+'1',p+'0'))
        if n%500==0:save()
    save()
    for parent in paths:
        accounting([dict(path=p[len(parent):]) for p in rows if p.startswith(parent)],[p[len(parent):] for p in queue if p.startswith(parent)])
    print(n,Counter(rows.values()),len(queue),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    target=ROOT_OUT/'ordinary-quartic-cover-v1.json';assert not target.exists()
    with stage('corner-cover'):run()
