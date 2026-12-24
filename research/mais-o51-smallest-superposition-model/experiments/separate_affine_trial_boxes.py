"""Exact feasible-trial cuts with renormalized open-face multiplier checks."""
import json,sys,hashlib,itertools
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from replay_affine_singular_cover import expected
from exact_root_input import decode
from separate_affine_singular_boxes import separate
from cover_affine_singular_exact import strictly_positive
from integer_bernstein_cover import coefficients,packed,halves
from progress_log import stage,emit

def prove(named,ends):
    for name,pair in named.items():
        if strictly_positive(pair[0],ends):return {'single_open_face':name}
    # All-zero coefficient positions can be allowed only when the final
    # nonnegative polynomial remains strictly positive on every admissible face.
    flat={k:(lo.ravel(),hi.ravel()) for k,(lo,hi) in named.items()}
    zero=np.logical_and.reduce([(lo==0)&(hi==0) for lo,hi in flat.values()]);keep=~zero
    if not keep.any():return None
    proof=separate({k:(lo[keep],hi[keep]) for k,(lo,hi) in flat.items()})
    if proof is None:return None
    if 'single' in proof:
        if strictly_positive(named[proof['single']][0],ends):return {'single_open_face':proof['single']}
        return None
    combined=np.zeros(next(iter(named.values()))[0].shape,dtype=np.int64)
    for name,shift,weight in zip(proof['names'],proof['shifts'],proof['integer_weights']):
        low=named[name][0];scaled=low>>shift if shift>0 else low<<(-shift)
        combined+=weight*scaled
    if not strictly_positive(combined,ends):return None
    return {'open_face_multiplier':proof}

def run():
    parent=ROOT/'experiments/output/affine-singular-multiplier-v1.json';prior=json.loads(parent.read_text())
    paths={r['path'] for r in prior['unresolved']};prefixes={p[:j] for p in paths for j in range(len(p)+1)}
    map_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';polys=expected(json.loads(map_path.read_text()))
    cut_path=ROOT/'experiments/output/affine-competitor-cuts-v1.json'
    cuts=json.loads(cut_path.read_text())
    for row in cuts['records']:polys['trial_'+str(row['divisor'])]=decode(row['polynomial'])
    degree=tuple(max(p.degree(x) for p in polys.values()) for x in next(iter(polys.values())).gens)
    with stage('exact-aligned-root-tables'):
        tables={k:coefficients(p,[(0,1)]*3,degrees=degree) for k,p in polys.items()}
    signs={'positive_H9':-1,'positive_D':-1,'negative_importance_num':1,'negative_penalty_num':1,
           'weak':-1,'axis1':1,'axis2':1,'swap_num':-1,'fold':1,'trial_4':1,'trial_2':1}
    results=[];pending=[];completed=0
    def visit(path,t,ends):
        nonlocal completed
        if path not in prefixes:return
        if path in paths:
            # Normalize afresh from exact integers, avoiding accumulated rounding.
            packed_t={k:packed(v) for k,v in t.items()};negate=lambda p:(-p[1],-p[0])
            base={k:(packed_t[k] if v>0 else negate(packed_t[k])) for k,v in signs.items()};base['negative_fold']=negate(packed_t['fold'])
            proofs={};p=prove(base,ends)
            if p:proofs['common']=p
            else:
                for label,key in [('interior_cusp','cusp'),('interior_zero_interference_derivative','interference_derivative'),('activation_seam','weak')]:
                    p=prove({**base,'extra_positive':packed_t[key],'extra_negative':negate(packed_t[key])},ends)
                    if p:proofs[label]=p
            (results if 'common' in proofs or len(proofs)==3 else pending).append({'path':path,'proofs':proofs})
            completed+=1
            if completed%25==0:emit('boundary-multiplier-progress',completed=completed,total=len(paths),excluded=len(results),unresolved=len(pending))
            return
        axis=len(path)%3;pairs={k:halves(v,axis) for k,v in t.items()};lo,hi,den=ends[axis]
        for bit in (0,1):
            child=path+str(bit)
            if child not in prefixes:continue
            box=list(ends);box[axis]=(2*lo,lo+hi,2*den) if bit==0 else (lo+hi,2*hi,2*den)
            visit(child,{k:v[bit] for k,v in pairs.items()},box)
    assert prove({'bad':(np.array([-1,1]),np.array([-1,1]))},[(0,1,1)]) is None
    assert prove({'positive':(np.array([0,1]),np.array([0,1]))},[(0,1,1)]) is not None
    assert prove({'false_face':(np.array([0,1]),np.array([0,1]))},[(1,2,4)]) is None
    visit('',tables,[(0,1,1)]*3)
    return {'status':'complete remainder exclusion' if not pending else 'partial boundary multiplier exclusions',
            'processed':completed,'excluded':results,'unresolved':pending,'false_face_control_rejected':True,
            'parent_sha256':hashlib.sha256(parent.read_bytes()).hexdigest(),'map_sha256':hashlib.sha256(map_path.read_bytes()).hexdigest(),
            'trial_cuts_sha256':hashlib.sha256(cut_path.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    p=ROOT/'experiments/output/affine-singular-trial-multiplier-v1.json'
    if p.exists():raise RuntimeError('Fresh output required')
    r=run();p.write_text(json.dumps(r,indent=2)+'\n');print(r['status'],r['processed'],len(r['unresolved']),flush=True)
