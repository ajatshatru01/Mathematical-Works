"""Validate portable M7 receipt integrity, then exercise negative controls."""
import sys,hashlib,json,copy
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'solver'))
from progress_log import emit,stage
def load(f):return json.loads(f.read_text(encoding='utf-8'))
def digest(x):return hashlib.sha256(x).hexdigest()
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def agreement(a):
    assert digest(canonical(a['jobs']))=='d31505536022d0fec05fc3c1f13e77c2bfc74c956a54b801ac3b7885d402b390'
    assert a['receipts'].keys()==a['jobs'].keys()
    assert digest(canonical(a['files']))==a['snapshots']['5']['sha256']
    for name,(mod,fn,args,ref) in a['jobs'].items():
        r=a['receipts'][name]
        assert r['samples']>0 and r['peak_bytes']>0 and r['seconds']>0 and r['cpu_seconds']>=0
        assert r['source_file'] in a['files'] and r['source_file']==(mod if mod.endswith('.py') else 'experiments/'+mod+'.py')
        if ref:assert ref in a['files']
def events(tie,seam):
    for obj,n,t,labels in [(tie,2,'tie',['++-+','++-+']),(seam,1,'interface',['++-+','++++'])]:
        assert obj['event_kind']==t and obj['axes']==[]
        assert obj['configurations']==2*n and obj['nonaxis_orbits']==n==len(obj['winning_orbits'])
        assert all(o['strong_feature']==1 and o['physical_chambers']==labels for o in obj['winning_orbits'])
        proof=obj['fresh_global_certificate']
        assert all(proof[k] for k in ('false_event_root_rejected','false_Bernstein_sign_rejected','false_uniform_band_rejected'))
def reject(f,*args):
    try:f(*args)
    except AssertionError:return
    raise RuntimeError('Accepted false claim')
def main():
    cert=root/'certificates'
    a=load(cert/'milestone-7-export-audit-v1.json')
    with stage('validate-file-digests',total=len(a['files'])):
        agreement(a)
        for i,(path,h) in enumerate(a['files'].items(),1):
            file=(root/path).resolve()
            assert file.is_relative_to(root) and digest(file.read_bytes())==h,path
            if i%100==0 or i==len(a['files']):emit('hashed',completed=i,total=len(a['files']))
    with stage('check-report-correspondence',total=len(a['jobs'])):
        for name,(_,fn,_,ref) in a['jobs'].items():
            if ref is None or fn.startswith('fixed'):continue
            expected=load(root/ref)
            if fn=='transverse':expected={k:expected[k] for k in ('above','mixed','common')}
            if fn=='half':
                for part in [expected]+[expected[k] for k in ('large','middle','small','crossover')]:
                    assert part.pop('elapsed_seconds')>=0
            assert digest(canonical(expected))==a['receipts'][name]['output_sha256'],name
        tie=load(cert/'unified-low-exchange-v1.json')
        seam=load(cert/'unified-activation-v1.json')
        events(tie,seam)
        join=load(cert/'hybrid-join-complete.json')
        assert join['common']==join['mixed']==[] and join['missing_and_altered_rejected']
        assert load(cert/'fiber-equation-audit-v1.json')['configuration_bound']==9184
        winner=load(cert/'singular-interface-winner-v1.json')
        assert winner['physical_nullity']==1 and winner['configurations']==2
    with stage('negative-controls'):
        bad=copy.deepcopy(a);del bad['receipts']['h2527'];reject(agreement,bad)
        bad=copy.deepcopy(a);del bad['jobs']['half'];reject(agreement,bad)
        bad=copy.deepcopy(a);bad['files']['PROBLEM.md']='0'*64;reject(agreement,bad)
        reject(events,dict(tie,configurations=2),seam)
        bad=copy.deepcopy(seam);bad['winning_orbits'][0]['strong_feature']=2;reject(events,tie,bad)
    print('Verified input hashes and report correspondence, five corruptions rejected. Use replay_m7_export.py to recompute proofs.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    main()
