"""Exact-integer Bernstein refinement, respecting the open parameter cube."""
import itertools,json,sys,time,hashlib
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from replay_affine_singular_cover import expected
from integer_bernstein_cover import coefficients,halves
from progress_log import stage,emit

def strictly_positive(table,ends):
    if table.min()<0:return False
    # A relative-interior Bernstein basis is strictly positive. Test every
    # admissible face; global cube endpoints are excluded by the domain.
    choices=[]
    for axis,(lo,hi,den) in enumerate(ends):
        choices.append([slice(None)]+([0] if lo>0 else [])+([-1] if hi<den else []))
    return all(np.asarray(table[key]).max()>0 for key in itertools.product(*choices))

def witness(t,ends):
    positive=lambda k:strictly_positive(t[k],ends)
    negative=lambda k:strictly_positive(-t[k],ends)
    for k in ('positive_H9','positive_D'):
        if t[k].max()<=0:return k+'<=0'
    for k in ('negative_importance_num','negative_penalty_num'):
        if t[k].min()>=0:return k+'>=0'
    if negative('weak'):return 'weak<0'
    for k in ('axis1','axis2'):
        if positive(k):return k+'>0'
    if negative('swap_num'):return 'swap_num<0'
    if positive('fold') or negative('fold'):return 'fold_nonzero'
    if positive('weak') and (positive('cusp') or negative('cusp')) and (positive('interference_derivative') or negative('interference_derivative')):return 'interior_nonminimum_fold'
    return None

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';polys=expected(json.loads(source.read_text()))
    with stage('exact-integer-root-tables'):
        tables={k:coefficients(p,[(0,1)]*3) for k,p in polys.items()}
    # q is strictly positive on the original open cube but not on a box
    # whose lower endpoint is an admissible interior face with value zero.
    assert strictly_positive(np.array([0,1],dtype=object),[(0,1,1)])
    assert not strictly_positive(np.array([0,1],dtype=object),[(1,2,4)])
    assert not strictly_positive(np.array([-1,1],dtype=object),[(0,1,1)])
    stack=[('',tables,[(0,1,1)]*3)];leaves=[];unresolved=[];visited=0
    while stack:
        path,t,ends=stack.pop();visited+=1;reason=witness(t,ends)
        if reason:leaves.append({'path':path,'reason':reason})
        elif len(path)>=24 or visited>=60000:
            unresolved.append(path)
            if visited>=60000:unresolved.extend(p for p,_,_ in stack);stack.clear()
        else:
            axis=len(path)%3;children={k:halves(v,axis) for k,v in t.items()};lo,hi,den=ends[axis]
            for bit in (1,0):
                box=list(ends);box[axis]=((lo+hi,2*hi,2*den) if bit else (2*lo,lo+hi,2*den))
                stack.append((path+str(bit),{k:v[bit] for k,v in children.items()},box))
        if visited%200==0:emit('exact-cover-progress',visited=visited,excluded=len(leaves),unresolved=len(unresolved),pending=len(stack))
    return {'status':'complete exclusion' if not unresolved else 'partial exact exclusion','visited':visited,'excluded_leaves':leaves,
            'unresolved_paths':unresolved,'max_depth':24,'max_nodes':60000,'open_face_controls_passed':True,
            'map_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    p=ROOT/'experiments/output/affine-singular-exact-cover-v1.json'
    if p.exists():raise RuntimeError('Fresh output required')
    r=run();p.write_text(json.dumps(r,indent=2)+'\n');print(r['status'],r['visited'],len(r['unresolved_paths']),flush=True)
