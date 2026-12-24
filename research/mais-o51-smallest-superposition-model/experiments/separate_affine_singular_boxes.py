"""Exact-verified nonnegative multipliers for surviving Bernstein boxes."""
import json,sys,time,hashlib
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from replay_affine_singular_cover import expected
from integer_bernstein_cover import coefficients,packed,packed_halves
from progress_log import stage,emit

def separate(named):
    for name,(lo,hi) in named.items():
        if lo.min()>0:return {'single':name}
    active={k:v for k,v in named.items() if v[1].max()>0}
    if not active:return None
    names=list(active);integers=[];shifts=[]
    for lo,hi in active.values():
        shift=max(1,int(abs(lo).max())).bit_length()-39
        integers.append((lo>>shift if shift>0 else lo<<(-shift)).ravel());shifts.append(shift)
    integers=np.stack(integers);floats=integers.astype(float)/(1<<39);n=len(names)
    indices=[0]
    for _ in range(18):
        rows=floats[:,indices].T
        lp=linprog([0]*n+[-1],A_ub=np.column_stack((-rows,np.ones(len(indices)))),b_ub=np.zeros(len(indices)),
                   A_eq=[[1]*n+[0]],b_eq=[1],bounds=[(0,1)]*n+[(-2,2)],method='highs')
        if not lp.success or lp.x[-1]<=1e-10:return None
        approx=lp.x[:-1]@floats;idx=int(np.argmin(approx))
        if approx[idx]>0:
            weights=np.clip(np.rint(lp.x[:-1]*(1<<20)),0,1<<20).astype(np.int64)
            if int(weights.sum())<(1<<22) and (weights@integers).min()>0:
                return {'names':names,'shifts':shifts,'integer_weights':list(map(int,weights))}
            return None
        if idx in indices:return None
        indices.append(idx)
    return None

def run():
    map_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';polys=expected(json.loads(map_path.read_text()))
    original=ROOT/'experiments/output/affine-singular-exact-cover-v1.json';old=json.loads(original.read_text())
    paths=set(old['unresolved_paths']);prefixes={p[:j] for p in paths for j in range(len(p)+1)}
    degree=tuple(max(p.degree(x) for p in polys.values()) for x in next(iter(polys.values())).gens)
    tables={}
    for i,(name,p) in enumerate(polys.items()):
        with stage('aligned-bernstein-table',polynomial=name,completed=i,total=len(polys)):
            tables[name]=packed(coefficients(p,[(0,1)]*3,degrees=degree))
    signs={'positive_H9':-1,'positive_D':-1,'negative_importance_num':1,'negative_penalty_num':1,
           'weak':-1,'axis1':1,'axis2':1,'swap_num':-1,'fold':1}
    negate=lambda pair:(-pair[1],-pair[0]);results=[];pending=[];processed=0
    # Negative control: x=0 cannot be excluded from -1<=x<=1 by x and -x.
    assert separate({'x':(np.array([-1,1]),np.array([-1,1])),'-x':(np.array([1,-1]),np.array([1,-1]))}) is None
    def visit(path,t):
        nonlocal processed
        if path not in prefixes:return
        if path in paths:
            base={k:(t[k] if sign>0 else negate(t[k])) for k,sign in signs.items()};base['negative_fold']=negate(t['fold'])
            proofs={};common=separate(base)
            if common:proofs['common']=common
            else:
                for label,key in [('interior_cusp','cusp'),('interior_zero_interference_derivative','interference_derivative'),('activation_seam','weak')]:
                    tests={**base,'extra_positive':t[key],'extra_negative':negate(t[key])}
                    answer=separate(tests)
                    if answer:proofs[label]=answer
            if 'common' in proofs or len(proofs)==3:results.append({'path':path,'proofs':proofs})
            else:pending.append({'path':path,'proved_cases':proofs})
            processed+=1
            if processed%50==0:emit('multiplier-progress',completed=processed,total=len(paths),excluded=len(results),unresolved=len(pending))
            return
        pairs={k:packed_halves(v,len(path)%3) for k,v in t.items()}
        for b in (0,1):visit(path+str(b),{k:v[b] for k,v in pairs.items()})
    visit('',tables)
    return {'status':'complete remainder exclusion' if not pending else 'partial multiplier exclusions',
            'processed':processed,'excluded':results,'unresolved':pending,'negative_control_passed':True,
            'base_sha256':hashlib.sha256(original.read_bytes()).hexdigest(),'map_sha256':hashlib.sha256(map_path.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    path=ROOT/'experiments/output/affine-singular-multiplier-v1.json'
    if path.exists():raise RuntimeError('Fresh output required')
    r=run();path.write_text(json.dumps(r,indent=2)+'\n');print(r['status'],r['processed'],len(r['unresolved']),flush=True)
