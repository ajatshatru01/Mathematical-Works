"""Bind the independently replayed partial covers and retain their remainder."""
import hashlib,json,platform
from pathlib import Path
from collections import Counter
import numpy,scipy,sympy
ROOT=Path(__file__).resolve().parents[1]

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def run():
    evidence={}
    def load(relative):
        path=ROOT/relative;evidence[relative]=sha(path);return json.loads(path.read_text())
    triples=[('affine-singular-exact-cover-v1.json','affine-exact-cover-replay-v1.json','replay_affine_exact_cover.py'),
             ('affine-singular-multiplier-v1.json','affine-multiplier-replay-v1.json','replay_affine_multiplier_witnesses.py'),
             ('affine-singular-trial-multiplier-v1.json','affine-trial-witness-replay-v1.json','replay_affine_trial_witnesses.py')]
    data=[]
    for artifact,certificate,checker in triples:
        report=load('experiments/output/'+artifact);check=load('certificates/'+certificate)
        assert check['input_sha256']==evidence['experiments/output/'+artifact]
        assert check['source_sha256']==sha(ROOT/'experiments'/checker)
        assert check['false_missing_region_rejected']
        data.append(report)
    base,mult,trial=data
    assert mult['base_sha256']==evidence['experiments/output/'+triples[0][0]]
    assert trial['parent_sha256']==evidence['experiments/output/'+triples[1][0]]
    for parent,child in ((base['unresolved_paths'],mult),([r['path'] for r in mult['unresolved']],trial)):
        leaves=[r['path'] for r in child['excluded']+child['unresolved']]
        assert len(leaves)==len(set(leaves)) and set(leaves)==set(parent)
    pending=trial['unresolved'];boxes=[];counts=Counter()
    for row in pending:
        lo=[0]*3;hi=[256]*3;assert len(row['path'])==24
        for i,bit in enumerate(row['path']):
            axis=i%3;mid=(lo[axis]+hi[axis])//2
            if bit=='0':hi[axis]=mid
            else:lo[axis]=mid
        if hi[1]<=3:kind='near_axis'
        else:
            assert lo==[255,255,0] and hi==[256,256,1]
            kind='dense_balanced_corner'
        counts[kind]+=1;boxes.append({'path':row['path'],'lower_numerators':lo,'upper_numerators':hi,'denominator':256,'region':kind})
    def completion_claim(complete,remaining):
        assert not complete or remaining==0
    try:completion_claim(True,len(pending))
    except AssertionError:pass
    else:raise AssertionError('False completion accepted')
    cutcheck=load('certificates/affine-trial-cut-check-v1.json')
    assert cutcheck['cut_sha256']==trial['trial_cuts_sha256']==sha(ROOT/'experiments/output/affine-competitor-cuts-v1.json')
    return {'status':'verified partial affine exclusion chain; universal claim unverified',
            'excluded_leaves':len(base['excluded_leaves'])+len(mult['excluded'])+len(trial['excluded']),
            'unresolved_leaves':len(pending),'remainder_regions':dict(counts),'remainder_boxes':boxes,
            'implication':'Every positive-penalty singular affine-weak global winner in the strict parameter domain lies in the retained union, subject to the stated physical-singularity reduction.',
            'not_claimed':['complete affine exclusion','other-chamber exclusion','model-wide singularity absence','model-wide continuum absence'],
            'false_completion_rejected':True,'evidence_sha256':evidence,
            'environment':{'python':platform.python_version(),'sympy':sympy.__version__,'numpy':numpy.__version__,'scipy':scipy.__version__},
            'source_sha256':sha(Path(__file__))}

if __name__=='__main__':
    out=ROOT/'certificates/affine-exclusion-audit-summary-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    report=run();out.write_text(json.dumps(report,indent=2)+'\n')
    print('VERIFIED partial chain:',report['excluded_leaves'],'excluded;',report['unresolved_leaves'],'unresolved')
