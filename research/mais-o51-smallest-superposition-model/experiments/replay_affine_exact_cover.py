"""Independent exact-cover accounting and open-face exclusion replay."""
import hashlib,itertools,json,sys
from fractions import Fraction
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from replay_affine_singular_cover import expected
from integer_bernstein_cover import coefficients,halves
from progress_log import emit,stage

def positive(a,ends):
    if a.min()<0:return False
    choices=[]
    for lo,hi,den in ends:
        choices.append([slice(None)]+([0] if lo else [])+([-1] if hi<den else []))
    return all(np.asarray(a[idx]).max()>0 for idx in itertools.product(*choices))

def accounting(rows,pending):
    paths=[r['path'] for r in rows]+list(pending);leaves=set(paths)
    assert len(paths)==len(leaves)
    for p in leaves:
        assert set(p)<=set('01') and all(p[:j] not in leaves for j in range(len(p)))
    assert sum((Fraction(1,2**len(p)) for p in leaves),Fraction(0))==1
    return leaves

def accepted(reason,t,ends):
    pos=lambda k:positive(t[k],ends)
    neg=lambda k:positive(-t[k],ends)
    nz=lambda k:pos(k) or neg(k)
    for k in ('positive_H9','positive_D'):
        if reason==k+'<=0':return t[k].max()<=0
    for k in ('negative_importance_num','negative_penalty_num'):
        if reason==k+'>=0':return t[k].min()>=0
    if reason=='weak<0':return neg('weak')
    if reason in ('axis1>0','axis2>0'):return pos(reason[:-2])
    if reason=='swap_num<0':return neg('swap_num')
    if reason=='fold_nonzero':return nz('fold')
    if reason=='interior_nonminimum_fold':return pos('weak') and nz('cusp') and nz('interference_derivative')
    return False

def run():
    source=ROOT/'experiments/output/affine-singular-exact-cover-v1.json';data=json.loads(source.read_text())
    map_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    assert hashlib.sha256(map_path.read_bytes()).hexdigest()==data['map_sha256']
    paths=accounting(data['excluded_leaves'],data['unresolved_paths'])
    try:accounting(data['excluded_leaves'][1:],data['unresolved_paths'])
    except AssertionError:pass
    else:raise AssertionError('Missing region accepted')
    assert positive(np.array([0,1]),[(0,1,1)])
    assert not positive(np.array([0,1]),[(1,2,4)])
    assert not positive(np.array([0,0]),[(0,1,1)])
    polys=expected(json.loads(map_path.read_text()))
    with stage('exact-replay-root-tables'):
        tables={k:coefficients(p,[(0,1)]*3) for k,p in polys.items()}
    rows={r['path']:r['reason'] for r in data['excluded_leaves']};pending=set(data['unresolved_paths'])
    seen=set();false_tested=False
    def visit(path,t,ends):
        nonlocal false_tested
        if path in pending:
            if not false_tested:
                assert not accepted('fold_nonzero',t,ends),'False exclusion accepted'
                false_tested=True
            seen.add(path);return
        if path in rows:
            assert accepted(rows[path],t,ends),path
            seen.add(path)
            if len(seen)%1000==0:emit('exact-cover-replay-progress',completed=len(seen),total=len(paths))
            return
        axis=len(path)%3;pairs={k:halves(v,axis) for k,v in t.items()};lo,hi,den=ends[axis]
        for bit in (0,1):
            box=list(ends);box[axis]=(2*lo,lo+hi,2*den) if bit==0 else (lo+hi,2*hi,2*den)
            visit(path+str(bit),{k:v[bit] for k,v in pairs.items()},box)
    visit('',tables,[(0,1,1)]*3);assert seen==paths and false_tested
    return {'status':'verified partial exact cover','excluded_leaves':len(rows),'unresolved_leaves':len(pending),
            'full_dyadic_accounting':True,'false_missing_region_rejected':True,'false_exclusion_rejected':True,
            'false_internal_face_rejected':True,'scope':'Partial affine exclusions only; no universal absence theorem',
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-exact-cover-replay-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED partial exact cover',flush=True)
