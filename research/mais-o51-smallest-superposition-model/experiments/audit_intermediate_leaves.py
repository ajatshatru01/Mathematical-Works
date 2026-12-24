"""Independent physical chamber replay of any completed prefix, with atomic progress."""
from audit_diagonal_band import *
from time import monotonic,sleep
import os
outdir=ROOT/'experiments/output'
def digest(rows):
    return hashlib.sha256(json.dumps(list(rows.items())).encode()).hexdigest()
def replay(name,log=None,save=True):
    file=outdir/f'intermediate-{name}.json'
    data=json.loads(file.read_text());tag=data['tag']
    assert tag in ('common','mixed')
    dest=outdir/f'validated-{name}.json'
    assert not save or not dest.exists()
    with stage('physical-models',chart=tag):
        f,g=map(models,('strong',tag))
        a,b=map(differentiated,('strong',tag))
        if tag=='common':l,r=map(diagonal_model,('strong',tag))
    counts=Counter();done=0;last=monotonic();seen={}
    def check(p,reason,depth=0):
        if reason.startswith('diagonal') and '0' not in p[::4] and len(p)%4==0:
            assert tag=='common' and reason in ('diagonal-','diagonal+')
            bound=signed(l,r,p)
            if not bound.contains(0):
                assert (bound>0 if reason=='diagonal+' else bound<0),p
                counts[reason]+=1
                return
            emit('refine-diagonal',path=p,bound=str(bound))
        u=tuple(p[j::4] for j in (1,0,2,3))
        try:
            if reason=='paired' or reason.startswith('diagonal'):
                try:counts[prove(a,b,u,tag)]+=1;return
                except Loose:pass
            counts[cross_decide(f,g,tag,u)]+=1
        except Empty:counts['infeasible']+=1
        except Loose:
            assert depth<10,p
            for bit in '01':check(p+bit,reason,depth+1)
    def checkpoint(finished=False):
        state=dict(completed=done,available=len(data['rows']),counts=counts,finished=finished)
        emit('independent-replay',**state)
        info=dict(**state,chart=tag,digest=digest(seen),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__,precision=ctx.prec)
        if save:
            tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(info,indent=2));os.replace(tmp,dest)
        return info
    with stage('physical-replay',chart=tag):
        while True:
            assert list(data['rows'].items())[:done]==list(seen.items())
            for p,v in list(data['rows'].items())[done:]:
                check(p,v);seen[p]=v;done+=1
                if done%500==0 or monotonic()-last>7:checkpoint();last=monotonic()
            if not log or (outdir/log/'completion.json').exists():
                update=json.loads(file.read_text())
                if update['rows']==seen:break
                data=update;continue
            if monotonic()-last>8:checkpoint();last=monotonic()
            sleep(2)
            data=json.loads(file.read_text())
        return checkpoint(True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    print(json.dumps(replay(*sys.argv[1:])))
