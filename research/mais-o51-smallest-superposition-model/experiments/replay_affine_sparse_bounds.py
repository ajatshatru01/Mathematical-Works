"""Replay both chart-bound implications, including their closed upper faces."""
import json,hashlib,itertools,sys
from pathlib import Path
import numpy as np
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode
from integer_bernstein_cover import coefficients

def strict_upper_faces(table):
    return table.min()>=0 and all(np.asarray(table[idx]).max()>0 for idx in itertools.product((slice(None),-1),repeat=table.ndim))

def run():
    rp=ROOT/'certificates/affine-sparse-bounds-v1.json';report=json.loads(rp.read_text());mp=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    assert report['input_sha256']==hashlib.sha256(mp.read_bytes()).hexdigest()
    maps={k:tuple(map(decode,v)) for k,v in json.loads(mp.read_text())['rational_maps'].items()};q,d,h=maps['value'][0].gens
    assert {r['bound'] for r in report['records']}=={'d_ge_q','f_ge_q_squared'}
    for row in report['records']:
        p=decode(row['polynomial']);a,b,c=p.gens;restored=p
        for x,n in zip(p.gens,row['removed_positive_variable_powers']):
            assert type(n) is int and n>=0;restored*=sp.Poly(x,*p.gens)**n
        if row['bound']=='d_ge_q':
            expr=-maps['weak_feasibility'][0].as_expr().subs({q:a*b,d:a,h:1-c},simultaneous=True)
            box=[(0,sp.Rational(3,256)),(0,1),(0,sp.Rational(1,256))]
        else:
            expr=maps['axis_gap_1'][0].as_expr().subs({q:a*b,d:a*b*c,h:1-a*a},simultaneous=True)
            box=[(0,sp.Rational(1,16)),(0,1),(0,1)]
        assert restored.set_domain(sp.QQ)==sp.Poly(expr,*p.gens,domain=sp.QQ)
        assert row['box']==[[str(a),str(b)] for a,b in box]
        bounds=coefficients(p,box);assert strict_upper_faces(bounds)
        assert not strict_upper_faces(-bounds)
    assert not strict_upper_faces(np.array([1,0]))
    return {'status':'independently verified sparse bounds d<q and 1-h<q^2',
            'closed_upper_faces_checked':True,'false_upper_face_rejected':True,'false_reversed_bound_rejected':True,
            'input_sha256':hashlib.sha256(rp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-sparse-bounds-replay-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED bounded sparse chart coverage',flush=True)
