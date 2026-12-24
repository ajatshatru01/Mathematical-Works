"""No-optimizer replay of either focused near-axis exclusion stage."""
import copy,hashlib,json,sys
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
MODE=sys.argv[1] if len(sys.argv)>1 else 'cusp'
assert MODE in ('cusp','gaps')
from exact_root_input import decode
from replay_affine_singular_cover import expected
from replay_affine_exact_cover import positive
from integer_bernstein_cover import coefficients,halves,packed
from progress_log import emit,stage

def check(proof,tests,ends):
    if 'single_open_face' in proof:
        assert proof['single_open_face'] in tests
        assert positive(tests[proof['single_open_face']][0],ends);return
    p=proof['open_face_multiplier'];names=p['names'];weights=p['integer_weights'];shifts=p['shifts']
    assert len(names)==len(weights)==len(shifts) and len(set(names))==len(names)
    assert all(type(w) is int and 0<=w<=1<<20 for w in weights) and sum(weights)<1<<22
    # Object integers deliberately avoid sharing the generator's int64 arithmetic.
    result=np.zeros(next(iter(tests.values()))[0].shape,dtype=object)
    for name,weight,shift in zip(names,weights,shifts):
        assert name in tests and type(shift) is int and -100<shift<100
        lo=tests[name][0].astype(object)
        scaled=lo//(2**shift) if shift>=0 else lo*(2**(-shift))
        result+=weight*scaled
    assert positive(result,ends)

def accounting(data,parent):
    paths=[r['path'] for r in data['excluded']+data['unresolved']]
    assert len(paths)==len(set(paths)) and set(paths)=={r['path'] for r in parent['unresolved'] if MODE=='gaps' or int(r['path'][1::3],2)<3}

def run():
    source=ROOT/('experiments/output/affine-near-axis-saturated-v1.json' if MODE=='cusp' else 'experiments/output/affine-near-axis-gaps-v1.json');data=json.loads(source.read_text())
    parent_path=ROOT/('experiments/output/affine-singular-trial-multiplier-v1.json' if MODE=='cusp' else 'experiments/output/affine-near-axis-saturated-v1.json');parent=json.loads(parent_path.read_text())
    assert hashlib.sha256(parent_path.read_bytes()).hexdigest()==data['parent_sha256'];accounting(data,parent)
    missing=copy.deepcopy(data);missing['excluded'].pop()
    try:accounting(missing,parent)
    except AssertionError:pass
    else:raise AssertionError('Omitted region accepted')
    assert not positive(np.array([0,1]),[(1,2,4)])
    map_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    cut_path=ROOT/'experiments/output/affine-competitor-cuts-v1.json'
    assert hashlib.sha256(map_path.read_bytes()).hexdigest()==data['map_sha256']
    assert hashlib.sha256(cut_path.read_bytes()).hexdigest()==data['trial_cuts_sha256']
    polys=expected(json.loads(map_path.read_text()))
    for row in json.loads(cut_path.read_text())['records']:polys['trial_'+str(row['divisor'])]=decode(row['polynomial'])
    sat_path=ROOT/'experiments/output/affine-axis-saturation-v1.json'
    assert hashlib.sha256(sat_path.read_bytes()).hexdigest()==data['saturation_sha256']
    polys['axis_cusp']=decode(next(r for r in json.loads(sat_path.read_text())['records'] if r['case']=='cusp')['final'])
    if MODE=='gaps':
        gp=ROOT/'experiments/output/affine-axis-gap-saturation-v2.json'
        assert hashlib.sha256(gp.read_bytes()).hexdigest()==data['gap_saturation_sha256']
        for r in json.loads(gp.read_text())['records']:polys['gap_'+r['case']]=decode(r['necessary_nonpositive'])
    degree=tuple(max(p.degree(x) for p in polys.values()) for x in next(iter(polys.values())).gens)
    with stage('trial-replay-root-tables'):
        tables={k:coefficients(p,[(0,1)]*3,degrees=degree) for k,p in polys.items()}
    rows={r['path']:r for r in data['excluded']};prefixes={p[:j] for p in rows for j in range(len(p)+1)}
    signs={'positive_H9':-1,'positive_D':-1,'negative_importance_num':1,'negative_penalty_num':1,
           'weak':-1,'axis1':1,'axis2':1,'swap_num':-1,'fold':1,'trial_4':1,'trial_2':1}
    if MODE=='gaps':signs.update(gap_axis1=1,gap_axis2=1)
    completed=0;false_checked=False
    def visit(path,t,ends):
        nonlocal completed,false_checked
        if path not in prefixes:return
        if path in rows:
            pt={k:packed(v) for k,v in t.items()};neg=lambda v:(-v[1],-v[0])
            base={k:pt[k] if s>0 else neg(pt[k]) for k,s in signs.items()};base['negative_fold']=neg(pt['fold'])
            proofs=rows[path]['proofs']
            def one(p,tests):
                nonlocal false_checked
                check(p,tests,ends)
                if not false_checked and 'open_face_multiplier' in p:
                    bad=copy.deepcopy(p);bad['open_face_multiplier']['integer_weights']=[0]*len(p['open_face_multiplier']['integer_weights'])
                    try:check(bad,tests,ends)
                    except AssertionError:pass
                    else:raise AssertionError('Zero multiplier accepted')
                    false_checked=True
            if 'common' in proofs:one(proofs['common'],base)
            else:
                for label,key in [('interior_cusp','cusp'),('interior_zero_interference_derivative','interference_derivative'),('activation_seam','weak')]:
                    assert label in proofs
                    extra={'extra_positive':pt[key],'extra_negative':neg(pt[key])}
                    if key=='cusp':extra.update(axis_positive=pt['axis_cusp'],axis_negative=neg(pt['axis_cusp']))
                    one(proofs[label],{**base,**extra})
            completed+=1
            if completed%10==0:emit('near-axis-witness-replay-progress',completed=completed,total=len(rows))
            return
        axis=len(path)%3;pairs={k:halves(v,axis) for k,v in t.items()};lo,hi,den=ends[axis]
        for bit in (0,1):
            child=path+str(bit)
            if child not in prefixes:continue
            box=list(ends);box[axis]=(2*lo,lo+hi,2*den) if bit==0 else (lo+hi,2*hi,2*den)
            visit(child,{k:v[bit] for k,v in pairs.items()},box)
    visit('',tables,[(0,1,1)]*3);assert completed==len(rows) and false_checked
    return {'status':'verified partial near-axis exclusions','stage':MODE,'replayed_exclusions':completed,'unresolved':len(data['unresolved']),
            'false_missing_region_rejected':True,'false_zero_multiplier_rejected':True,'false_internal_face_rejected':True,
            'optimizer_called':False,'integer_arithmetic':'unbounded Python integers',
            'scope':'Trial witness replay; not a complete affine or model-wide theorem',
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/('certificates/affine-near-axis-'+MODE+'-replay-v1.json')
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED trial exclusion witnesses',flush=True)
