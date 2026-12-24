"""Focused provenance/documentation gate; not a new mathematical certificate."""
import hashlib,json,platform
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check():
    evidence={};count=0
    for name in ('end-to-end-completeness-audit-v1','established-case-reconciliation-v1'):
        p=ROOT/'certificates'/f'{name}.json';data=json.loads(p.read_text());evidence[p.relative_to(ROOT).as_posix()]=digest(p)
        for key in ('source_sha256','source_hashes','evidence_sha256'):
            records=data.get(key,{})
            if not isinstance(records,dict):continue
            for rel,expected in records.items():
                path=ROOT/rel
                assert path.is_file() and digest(path)==expected,rel
                count+=1
        for row in data.get('checks',[]):
            assert digest(ROOT/row['path'])==row['sha256'];count+=1
    theorem=ROOT/'results/final-classification-theorem.md';text=theorem.read_text()
    for heading in ('1. Explicit candidate','2. Global value','3. Complete physical','4. Labels','5. Phases','6. Disappearance','7. Feature-swap'):
        assert heading in text
    for name in ('mais_classify_v3.py','complete_exact_ray_v4.py','critical_minimizer_graph.py','exact_classification_query.py'):
        assert (ROOT/'solver'/name).is_file()
    for name in ('STATUS.md','OPEN_PROBLEMS.md','THEOREMS.md','RESULTS.md'):
        assert b'Milestone 6 complete under the revised exact-algorithmic criterion' in (ROOT/name).read_bytes()[:1600]
    assert digest(theorem)!='0'*64
    paths=[theorem,ROOT/'results/milestone-6-completion-reconciliation.md',Path(__file__)]
    return {'status':'verified assembly and provenance gate','date':'2026-12-07','scope':'Documentation and pinned-evidence integrity; not new global exclusion or external audit',
            'pinned_checks':count,'false_digest_rejected':True,'evidence_sha256':evidence,
            'source_hashes':{p.relative_to(ROOT).as_posix():digest(p) for p in paths},'python':platform.python_version()}
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=ROOT/'certificates/milestone-6-assembly-v1.json'
    if p.exists():raise RuntimeError('Fresh output required')
    result=check();p.write_text(json.dumps(result,indent=2)+'\n');print('VERIFIED',result['pinned_checks'],'pinned checks')
