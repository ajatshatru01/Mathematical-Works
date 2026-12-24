"""Independent prefix coverage via sorted integer endpoints. No polynomial evaluation."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import platform,sys,json
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'solver'))
from progress_log import stage,emit
def read(path):return json.loads(path.read_text())
def digest(path):return sha256(path.read_bytes()).hexdigest()
def sweep(ps):
    intervals=[]
    for p in ps:
        assert len(p)<=64 and set(p)<=set('01')
        x=int(p or '0',2);shift=64-len(p)
        intervals.append((x<<shift,(x+1)<<shift))
    end=0
    for l,r in sorted(intervals):
        assert l==end<r
        end=r
    assert end==1<<64
def reject(ps):
    try:sweep(ps)
    except AssertionError:return
    raise AssertionError('bad coverage accepted')
def run():
    cert=root/'certificates';out=root/'experiments/output'
    common=read(cert/'hybrid-join-complete.json')
    prior=read(cert/'common-frontier-small-ratios.json')
    v5=read(cert/'intermediate-frontier-v5.json')
    assert not common['mixed'] and not common['common'] and not v5['mixed']
    assert common['base']==digest(cert/'common-frontier-small-ratios.json')
    assert prior['base']==digest(cert/'intermediate-frontier-v5.json')
    roots=set(v5['common']);assert len(roots)==1278
    with stage('check-false-claims'):
        reject(['0','10']);reject(['0','00','1']);reject(['0','1','1'])
    leaves=[];extra=0;deferred=0
    reports={**prior['reports'],**common['reports']}
    with stage('common-sweep',total=len(reports)):
        for i,(name,r) in enumerate(reports.items(),1):
            path=out/f'intermediate-{name}.json'
            assert digest(path)==r['tree']
            info=read(path);assert not info['queue']
            assert set(info['roots'])<=roots
            leaves.extend(info['rows']);leaves.extend(info['pending'])
            if info['pending']:
                new=read(cert/f'reduced-common-{name}.json')['results'][name]
                assert new['roots']==len(info['pending'])
                assert new['input']==sha256(json.dumps(info['pending']).encode()).hexdigest()
                extra+=sum(new['counts'].values());deferred+=new['roots']
            emit('checked',group=name,completed=i,total=len(reports))
        assert all(p[:20] in roots for p in leaves)
        # Each parent is an integer interval of width 2^44 on this grid.
        groups={p:[] for p in roots}
        for p in leaves:groups[p[:20]].append(p[20:])
        for ps in groups.values():
            sweep(ps);reject(ps[1:]);reject(ps+[ps[0]])
    mixed=0;tiles=Counter()
    with stage('mixed-sweep',total=len(v5['reports'])):
        for name,signature in v5['reports'].items():
            report=cert/f'strip-physical-{name}-v1.json'
            assert signature==digest(report)
            r=read(report);file=out/f'strip-physical-{name}.json'
            assert r['input']==digest(file)
            tree=read(file)
            assert not tree['pending'] and not tree['queue'] and tree['mixed']
            assert tree['domain']==r['domain']
            a,b,c,d=tree['domain']
            tiles.update((u,v) for u in range(a,b) for v in range(c,d))
            ps=list(tree['rows']);sweep(ps);reject(ps[1:]);reject(ps+[ps[0]])
            mixed+=len(ps);emit('checked',group=name,leaves=len(ps))
        assert tiles==Counter((u,v) for u in range(1,5) for v in range(4,30))
    return dict(common_parents=len(roots),primary=len(leaves)-deferred,residual_parents=deferred,refined=extra,mixed_tiles=len(tiles),mixed_leaves=mixed,controls=['missing','overlap','duplicate'],source=digest(Path(__file__)),python=platform.python_version(),scope='coverage only, assumes component exclusions')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    f=root/'certificates/strict-interval-sweep-v1.json'
    ans=run()
    if f.exists():assert read(f)==ans
    else:f.write_text(json.dumps(ans,indent=2))
    print(json.dumps(ans))
