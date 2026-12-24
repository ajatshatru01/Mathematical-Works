"""Join common suffix covers including the independently profiled quartic."""
from check_common_frontier import run as initial, partition,low,high
from check_intermediate_joins import *
from audit_intermediate_leaves import digest as rowhash
import sys
def run(names,full=False):
    cert=ROOT/'certificates'
    prior=cert/'common-frontier-small-ratios.json'
    data=read(prior)
    assert initial(low[:3]+high[:4]+low[3:])==data
    base=cert/'intermediate-frontier-v5.json'
    remaining=set(data['common']);reports={}
    def proof(name,roots):
        path=ROOT_OUT/f'intermediate-{name}.json'
        t=read(path)
        assert t['tag']=='common' and t['side']=='high'
        assert sorted(roots)==sorted(t['roots']) and t['parent']==digest(base)
        assert t['source']==src('hybrid_common')
        rfile=ROOT_OUT/f'validated-{name}.json';r=read(rfile)
        assert r['source']==src('audit_hybrid_common' if name=='h27' else 'audit_common_stream')
        assert r['finished'] and r['completed']==len(t['rows'])==r['available']
        assert rowhash(t['rows'])==r['digest'] and r['precision']==256
        assert not t['queue']
        ps=list(t['rows'])+t['pending']
        partition(ps,roots)
        negative(lambda:partition(ps[:-1],roots))
        wrong=t['rows'].copy();wrong[ps[0]]='wrong sign'
        assert rowhash(wrong)!=r['digest']
        ans=dict(tree=digest(path),audit=digest(rfile),parents=len(roots),leaves=len(t['rows']),pending_for_quartic=len(t['pending']),counts=r['counts'])
        if t['pending']:
            f=cert/f'reduced-common-{name}.json'
            u=read(f)
            assert u['precision']==256 and u['reversed_derivatives_rejected']
            for key in ('audit_reduced_common','physical_reduced_fourth','audit_hybrid_common'):assert u['sources'][key]==src(key)
            j=u['results'][name]
            def verify(paths):
                assert len(paths)==j['roots'] and j['input']==__import__('hashlib').sha256(json.dumps(paths).encode()).hexdigest()
                assert j['tested']==2*sum(j['counts'].values())-len(paths)
            verify(t['pending']);negative(lambda:verify(t['pending'][1:]))
            ans.update(reduced=digest(f),quartic_counts=j['counts'])
        return ans
    for name in names:
        assert name in high[4:]
        lo,hi={'h2124':(21,24),'h24':(24,25),'h2527':(25,27),'h27':(27,28)}[name]
        roots={p for p in data['common'] if lo<=int(p[1::4],2)<hi}
        assert roots and roots<=remaining
        reports[name]=proof(name,roots)
        remaining-=roots
        emit('hybrid-join',group=name,parents=len(roots),remaining=len(remaining))
    if full:assert not remaining and not data['mixed']
    print('Unresolved common parents:',len(remaining),'out of',len(data['common']))
    return dict(base=digest(prior),source=digest(Path(__file__)),reports=reports,common=sorted(remaining),mixed=[],missing_and_altered_rejected=True,status='partial' if remaining else 'complete strict interiors')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    label=sys.argv[1];full=label=='complete'
    path=ROOT/f'certificates/hybrid-join-{label}.json'
    result=run(high[4:] if full else sys.argv[2:],full)
    if path.exists():assert read(path)==result
    else:path.write_text(json.dumps(result,indent=2))
