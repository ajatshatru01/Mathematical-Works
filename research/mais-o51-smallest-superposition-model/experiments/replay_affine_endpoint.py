"""Independent endpoint identity and three closed-cone Bernstein checks."""
import json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode
from replay_affine_singular_cover import expected
from integer_bernstein_cover import coefficients

def run():
    src=ROOT/'experiments/output/affine-endpoint-exclusion-v1.json';data=json.loads(src.read_text())
    mp=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';assert data['input_sha256']==hashlib.sha256(mp.read_bytes()).hexdigest()
    ps=expected(json.loads(mp.read_text()));F=ps['fold'];q,d,h=F.gens
    H=decode(data['H']);assert (H-ps['negative_penalty_num']-sp.Poly(sp.Rational(1,72)+(1-d)/64,q,d,h)*F).is_zero
    assert len(data['records'])==3 and {r['pivot'] for r in data['records']}=={0,1,2}
    for row in data['records']:
        assert row['excluded_paths']==[''] and not row['unresolved_paths']
        p=decode(row['polynomial']);u,v,w=p.gens;coords=[None]*3;coords[row['pivot']]=u
        other=[i for i in range(3) if i!=row['pivot']];coords[other[0]]=u*v;coords[other[1]]=u*w
        direct=sp.Poly(H.as_expr().subs({q:1-coords[0],d:1-coords[1],h:coords[2]},simultaneous=True),u,v,w,domain=sp.QQ)
        assert p*sp.Poly(u*u,u,v,w,domain=sp.QQ)==direct
        table=coefficients(p,[(0,sp.Rational(1,256)),(0,1),(0,1)])
        assert table.min()>0 and (-table).min()<0
    prior=ROOT/'certificates/affine-near-axis-completion-v1.json';previous=json.loads(prior.read_text());assert previous['remaining_affine_boxes']==1 and previous['unresolved_target_boxes']==0
    return {'status':'independently verified complete affine-weak singular-global-winner exclusion',
            'endpoint_cones_checked':3,'false_reversed_inequalities_rejected':True,
            'scope':'0<S<1, positive importance and penalty; ordered affine-weak chamber including its activation seam. Other two weak-output chambers remain separate.',
            'proof':'At a singular stationary winner F=0 and the positive-penalty numerator is negative. H equals that numerator on F=0. Three maximum-coordinate cones prove H>0 throughout the sole remaining box.',
            'endpoint_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'near_axis_completion_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-singularity-exclusion-complete-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED full affine-weak exclusion',flush=True)
