"""Independent no-LP replay of stored integer multiplier witnesses."""
import json,sys,hashlib,copy
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from replay_affine_singular_cover import expected
from integer_bernstein_cover import coefficients,packed,packed_halves
from progress_log import stage,emit

def check_proof(proof,tests):
    if 'single' in proof:
        assert proof['single'] in tests and tests[proof['single']][0].min()>0;return
    names=proof['names'];shifts=proof['shifts'];weights=proof['integer_weights']
    assert len(names)==len(shifts)==len(weights) and len(set(names))==len(names)
    assert all(isinstance(w,int) and 0<=w<=1<<20 for w in weights) and sum(weights)<1<<22
    result=np.zeros(next(iter(tests.values()))[0].shape,dtype=np.int64)
    for name,shift,weight in zip(names,shifts,weights):
        assert name in tests and isinstance(shift,int)
        lo=tests[name][0];assert shift==max(1,int(abs(lo).max())).bit_length()-39
        integers=lo>>shift if shift>0 else lo<<(-shift)
        assert int(abs(integers).max())<=1<<39
        result+=weight*integers
    assert result.min()>0

def accounting(report,parent):
    excluded=[r['path'] for r in report['excluded']];pending=[r['path'] for r in report['unresolved']]
    assert len(set(excluded+pending))==len(excluded)+len(pending)
    assert set(excluded+pending)==set(parent['unresolved_paths'])

def verify():
    source=ROOT/'experiments/output/affine-singular-multiplier-v1.json';data=json.loads(source.read_text())
    parent_path=ROOT/'experiments/output/affine-singular-exact-cover-v1.json';parent=json.loads(parent_path.read_text())
    assert hashlib.sha256(parent_path.read_bytes()).hexdigest()==data['base_sha256'];accounting(data,parent)
    omitted=copy.deepcopy(data);omitted['unresolved'].pop()
    try:accounting(omitted,parent)
    except AssertionError:pass
    else:raise AssertionError('Missing region accepted')
    map_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';assert hashlib.sha256(map_path.read_bytes()).hexdigest()==data['map_sha256']
    polys=expected(json.loads(map_path.read_text()));degree=tuple(max(p.degree(x) for p in polys.values()) for x in next(iter(polys.values())).gens)
    with stage('replay-aligned-tables'):
        tables={k:packed(coefficients(p,[(0,1)]*3,degrees=degree)) for k,p in polys.items()}
    rows={r['path']:r for r in data['excluded']};prefixes={p[:j] for p in rows for j in range(len(p)+1)}
    signs={'positive_H9':-1,'positive_D':-1,'negative_importance_num':1,'negative_penalty_num':1,'weak':-1,'axis1':1,'axis2':1,'swap_num':-1,'fold':1}
    completed=0;false_checked=False
    def visit(path,t):
        nonlocal completed,false_checked
        if path not in prefixes:return
        if path in rows:
            neg=lambda a:(-a[1],-a[0]);base={k:(t[k] if v>0 else neg(t[k])) for k,v in signs.items()};base['negative_fold']=neg(t['fold'])
            proofs=rows[path]['proofs']
            if 'common' in proofs:check_proof(proofs['common'],base)
            else:
                for label,key in [('interior_cusp','cusp'),('interior_zero_interference_derivative','interference_derivative'),('activation_seam','weak')]:
                    assert label in proofs;check_proof(proofs[label],{**base,'extra_positive':t[key],'extra_negative':neg(t[key])})
            for p in proofs.values():
                if not false_checked and 'integer_weights' in p:
                    wrong=copy.deepcopy(p);wrong['integer_weights']=[0]*len(p['integer_weights'])
                    try:check_proof(wrong,{**base,'extra_positive':t['cusp'],'extra_negative':neg(t['cusp'])})
                    except AssertionError:pass
                    else:raise AssertionError('Zero multipliers accepted')
                    false_checked=True
            completed+=1
            if completed%250==0:emit('multiplier-replay-progress',completed=completed,total=len(rows))
            return
        pairs={k:packed_halves(v,len(path)%3) for k,v in t.items()}
        for j in (0,1):visit(path+str(j),{k:v[j] for k,v in pairs.items()})
    visit('',tables);assert completed==len(rows) and false_checked
    return {'status':'verified partial multiplier exclusions','replayed_exclusions':completed,'unresolved':len(data['unresolved']),
            'false_missing_region_rejected':True,'false_zero_multiplier_rejected':True,'optimizer_called':False,
            'scope':'Checks the stored multiplier exclusions, not completion of the affine or model-wide theorem',
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    out=ROOT/'certificates/affine-multiplier-replay-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(verify(),indent=2)+'\n');print('VERIFIED stored integer multiplier exclusions',flush=True)
