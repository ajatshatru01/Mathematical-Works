"""Correlated Schur and parabolic fourth tests, with progress and resumable rows."""
from singular_band_search import *
from ordinary_implicit_chart import prepare,test,controls
from collections import defaultdict
def run(lo,hi,depth,limit,name):
    out=ROOT_OUT/f'common-joint-{name}.json';assert not out.exists()
    with stage('scalar-derivatives'):
        todo,sha=roots('common',lo,hi)
        fs={t:prepare(t) for t in ('strong','common')}
        controls(fs,'common',test)
    stack=[];rows={};openpaths=[];done=n=0;last=monotonic()
    def save():
        counts=dict(Counter(rows.values()))
        emit('common-progress',visited=n,total_roots=len(todo),completed_roots=done,queued=len(stack),unresolved=len(openpaths),counts=counts)
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(lo=lo,hi=hi,roots=todo,parent=sha,done=done,stack=stack,pending=openpaths,rows=rows,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out)
    with stage('joint-common',node_limit=limit,max_depth=depth):
        save()
        for prefix in todo:
            stack=[prefix]
            while stack and n<limit:
                p=stack.pop();n+=1;coords=box(p);why=None
                if len(p)>=26 and coords[1][0]*8>=7*2**coords[1][1]:
                    z=fourth(coords)
                    if isinstance(z,str):
                        if z=='bias':why='time'
                    elif z<0:why='quartic'
                if not why:why=test(fs,'common',coords)
                if why not in ('retain','wide'):rows[p]=why
                elif len(p)>=depth:openpaths.append(p)
                else:stack.extend((p+'1',p+'0'))
                if n%250==0 or monotonic()-last>6:save();last=monotonic()
            if stack:break
            done+=1
        save()
        for prefix in todo[:done]:
            accounting([dict(path=p[len(prefix):]) for p in rows if p.startswith(prefix)],[p[len(prefix):] for p in openpaths if p.startswith(prefix)])
        print(json.dumps(dict(nodes=n,roots_done=done,roots_total=len(todo),open=len(openpaths),counts=Counter(rows.values()))))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(*map(int,sys.argv[1:5]),sys.argv[5])
