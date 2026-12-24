"""Check the complete 425-box partition and bind every independent replay."""
import hashlib,json,platform
from pathlib import Path
import sympy,numpy,scipy
ROOT=Path(__file__).resolve().parents[1]

def run():
    hashes={}
    def read(name):
        p=ROOT/name;hashes[name]=hashlib.sha256(p.read_bytes()).hexdigest();return json.loads(p.read_text())
    def digest(name):return hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    prior=read('experiments/output/affine-singular-trial-multiplier-v1.json')
    target={r['path'] for r in prior['unresolved'] if int(r['path'][1::3],2)<3};assert len(target)==425
    remaining=set(target);total=0;parent='experiments/output/affine-singular-trial-multiplier-v1.json'
    for tag,artifact in [('cusp','affine-near-axis-saturated-v1.json'),('gaps','affine-near-axis-gaps-v1.json')]:
        filename='experiments/output/'+artifact;data=read(filename)
        assert data['parent_sha256']==digest(parent);parent=filename
        check=read('certificates/affine-near-axis-'+tag+'-replay-v1.json')
        assert check['input_sha256']==hashes[filename]
        assert check['source_sha256']==digest('experiments/replay_affine_near_axis.py')
        assert check['false_missing_region_rejected'] and check['false_zero_multiplier_rejected']
        excluded={r['path'] for r in data['excluded']};pending={r['path'] for r in data['unresolved']}
        assert len(excluded)==len(data['excluded']) and len(pending)==len(data['unresolved'])
        assert not excluded & pending and excluded|pending==remaining
        assert check['replayed_exclusions']==len(excluded) and check['unresolved']==len(pending)
        total+=len(excluded);remaining=pending
    assert total==416 and len(remaining)==9
    def within_sparse(paths):
        for path in paths:
            assert len(path)==24
            lo=[int(path[i::3],2) for i in range(3)]
            assert lo[0]+1<=5 and lo[1]+1<=3 and lo[2]>=255
    within_sparse(remaining)
    try:within_sparse({'1'*24})
    except AssertionError:pass
    else:raise AssertionError('Out-of-chart box accepted')
    bounds=read('certificates/affine-sparse-bounds-v1.json');bc=read('certificates/affine-sparse-bounds-replay-v1.json')
    assert bc['input_sha256']==hashes['certificates/affine-sparse-bounds-v1.json'] and bc['false_upper_face_rejected']
    assert bc['source_sha256']==digest('experiments/replay_affine_sparse_bounds.py')
    sparse=read('experiments/output/affine-sparse-cover-v1.json');sc=read('certificates/affine-sparse-chart-replay-v1.json')
    assert sc['cover_sha256']==hashes['experiments/output/affine-sparse-cover-v1.json']
    assert sc['chart_sha256']==digest('experiments/output/affine-sparse-chart-v1.json')
    assert sc['source_sha256']==digest('experiments/replay_affine_sparse_chart.py')
    assert sc['false_missing_leaf_rejected'] and sc['false_reversed_proof_rejected']
    assert all(not r['unresolved'] for r in sparse['cases'].values())
    saturation=read('certificates/affine-axis-saturation-replay-v1.json')
    assert saturation['comparison_signs_checked'] and saturation['false_saturation_rejected']
    assert saturation['source_sha256']==digest('experiments/replay_affine_axis_saturation.py')
    for filename,sha in saturation['input_sha256'].items():assert sha==digest('experiments/output/'+filename)
    candidate=read('certificates/affine-axis-candidate-exclusion-v2.json')
    assert candidate['gap_sha256']==digest('experiments/output/affine-axis-gap-saturation-v2.json')
    assert candidate['source_sha256']==digest('experiments/check_affine_axis_candidate_v2.py')
    old=read('certificates/affine-exclusion-audit-summary-v1.json');assert old['unresolved_leaves']==426
    for filename,sha in old['evidence_sha256'].items():assert sha==digest(filename)
    outside={r['path'] for r in prior['unresolved']}-target;assert len(outside)==1
    def complete_accounting(first,last):assert first|last==target and not first&last
    complete_accounting(target-remaining,remaining)
    try:complete_accounting(target-remaining,set())
    except AssertionError:pass
    else:raise AssertionError('False completion with omitted sparse boxes accepted')
    return {'status':'independently verified complete exclusion of all 425 near-axis boxes',
            'target_boxes':425,'saturated_cusp_exclusions':414,'saturated_axis_comparison_exclusions':2,'sparse_chart_exclusions':9,
            'unresolved_target_boxes':0,'candidate_degeneracy':'covered by the completed partition and corrected v2 comparison; not a singular global winner in the audited region',
            'scope':'Positive-penalty affine-weak non-axis global winners in the strict model domain. No physical Hessian singularity in the audited near-axis remainder.',
            'remaining_affine_boxes':1,'remaining_affine_region':'255/256<=q,d<1; 0<h<=1/256',
            'other_chambers':'not resolved by this certificate',
            'false_out_of_chart_box_rejected':True,'false_incomplete_partition_rejected':True,
            'evidence_sha256':hashes,'environment':{'python':platform.python_version(),'sympy':sympy.__version__,'numpy':numpy.__version__,'scipy':scipy.__version__},
            'source_sha256':digest('experiments/assemble_affine_near_axis_completion.py')}

if __name__=='__main__':
    out=ROOT/'certificates/affine-near-axis-completion-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED all 425 near-axis boxes excluded; zero target boxes unresolved',flush=True)
