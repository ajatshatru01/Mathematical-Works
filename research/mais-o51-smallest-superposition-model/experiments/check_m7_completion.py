"""Check Milestone 7 synthesis against the immutable replay receipt."""
import re
from copy import deepcopy
from check_m7_export import root, load, digest, main as audit, reject, stage

def verify(record, replay):
    assert record['milestone']==7 and record['status']=='complete'
    assert record['anchor_selector']=={'required':False,'executed':False}
    assert record['next_milestone']==8
    assert len(replay['jobs'])==len(replay['receipts'])==record['successful_jobs']==109
    assert len(replay['failed_attempts'])==16
    assert all(key in replay['receipts'] for _,key in replay['failed_attempts'])
    assert set(record['evidence'])=={'results/milestone-7-completion.md',
        'results/milestone-7-export-audit.md','certificates/milestone-7-export-audit-v1.json',
        'experiments/check_m7_completion.py'}
    for name,h in record['evidence'].items():
        assert digest((root/name).read_bytes())==h,name
    page=root/'results/milestone-7-completion.md'
    text=page.read_text(encoding='utf8')
    assert '**Milestone 7 complete**' in text and '**optional and unrun**' in text
    for link in re.findall(r'\]\(([^)#]+)',text):
        p=(page.parent/link).resolve()
        assert p.is_relative_to(root) and p.is_file(),link
    cert=root/'certificates'
    assert len(load(cert/'unequal-three-fifths-ray-replay.json')['panel_exclusion_leaves'])==27
    assert len(load(cert/'unequal-low-complete-ray-v6.json')['panels'])==56
    assert load(cert/'affine-near-axis-completion-v1.json')['unresolved_target_boxes']==0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    audit()
    with stage('milestone-7-reconciliation'):
        a=load(root/'certificates/milestone-7-export-audit-v1.json')
        r=load(root/'certificates/milestone-7-completion-v1.json')
        verify(r,a)
        bad=deepcopy(r)
        bad['anchor_selector']['executed']=True
        reject(verify,bad,a)
        reject(verify,dict(r,successful_jobs=108),a)
        reject(verify,dict(r,evidence={}),a)
    print('Milestone 7 complete. Three additional false claims rejected.')
