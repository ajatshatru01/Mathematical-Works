"""Verify the actual trees against the v5 frontier and bind physical replays."""
from check_intermediate_joins import *
from check_mixed_complete import run as previous
from audit_intermediate_leaves import digest as rowhash
from replay_affine_exact_cover import accounting
import sys
low=['low14a','low1518','low1821','low2124b','low2426b']
high=['h14','h1518','h1820','h20','h2124','h24','h2527','h27']
def partition(ps,roots):
    groups={p:[] for p in roots}
    for p in ps:
        assert p[:20] in groups
        groups[p[:20]].append(dict(path=p[20:]))
    for group in groups.values():accounting(group,[])
def run(names,complete=False):
    cert=ROOT/'certificates';base=cert/'intermediate-frontier-v5.json'
    z=read(base);assert previous()==z and not z['mixed']
    allroots=set(z['common']);remaining=allroots.copy();reports={}
    assert len(allroots)==1278 and all(len(p)==20 for p in allroots)
    for i,name in enumerate(names,1):
        p=ROOT_OUT/f'intermediate-{name}.json'
        f=ROOT_OUT/f'validated-{name}.json'
        t=read(p);r=read(f)
        assert t['parent']==digest(base) and t['tag']==r['chart']=='common'
        assert t['side'] in ('low','high')
        islow=t['side']=='low'
        assert t['source']==src(('resume_paired_frontier' if name.endswith('b') else 'frontier_paired') if islow else 'hybrid_common')
        assert r['source']==src('audit_intermediate_leaves' if islow else 'audit_hybrid_common')
        assert r['finished'] and r['completed']==r['available']==len(t['rows'])
        assert not t['pending'] and not t['queue'] and r['digest']==rowhash(t['rows'])
        roots={p for p in allroots if t['lo']<=int(p[1::4],2)<t['hi'] and (int(p[::4],2)<16)==islow}
        assert roots and roots<=remaining and sorted(roots)==sorted(t['roots'])
        partition(t['rows'],roots)
        negative(lambda:partition(list(t['rows'])[1:],roots))
        wrong=t['rows'].copy();wrong[next(iter(wrong))]='invalid'
        assert rowhash(wrong)!=r['digest']
        remaining-=roots
        reports[name]=dict(roots=len(roots),leaves=len(t['rows']),tree=digest(p),replay=digest(f),checks=r['counts'])
        emit('tree',name=name,completed=i,total=len(names),remaining=len(remaining))
    if complete:assert not remaining
    print('Verified',len(allroots)-len(remaining),'of',len(allroots),'roots,',sum(r['leaves'] for r in reports.values()),'leaves.',len(remaining),'remaining.')
    return dict(base=digest(base),source=digest(Path(__file__)),reports=reports,common=sorted(remaining),mixed=[],missing_and_altered_rejected=True,status='partial' if remaining else 'both strict chambers excluded')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    label=sys.argv[1];complete=label=='complete'
    names=low+high if complete else sys.argv[2:]
    path=ROOT/f'certificates/common-frontier-{label}.json'
    report=run(names,complete)
    if path.exists():assert read(path)==report
    else:path.write_text(json.dumps(report,indent=2))
