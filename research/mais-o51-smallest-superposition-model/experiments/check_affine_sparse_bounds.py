"""Prove scale-adapted bounds d<q and 1-h<q^2 for the sparse remainder."""
import json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from integer_bernstein_cover import coefficients
from replay_affine_exact_cover import positive
from progress_log import stage

def strip(p):
    factors=[]
    for x in p.gens:
        count=0
        while True:
            div,rem=sp.div(p,sp.Poly(x,*p.gens))
            if not rem.is_zero:break
            p=div;count+=1
        factors.append(count)
    return p,factors

def run():
    src=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';maps={k:tuple(map(decode,v)) for k,v in json.loads(src.read_text())['rational_maps'].items()}
    q,d,h=maps['value'][0].gens;u,f,v,y=sp.symbols('u f v y');records=[]
    cases=[('d_ge_q',-maps['weak_feasibility'][0].as_expr(),{q:d*u,h:1-f},(d,u,f),[(0,sp.Rational(3,256)),(0,1),(0,sp.Rational(1,256))]),
           ('f_ge_q_squared',maps['axis_gap_1'][0].as_expr(),{q:v*u,d:v*u*y,h:1-v*v},(v,u,y),[(0,sp.Rational(1,16)),(0,1),(0,1)])]
    for label,expr,sub,gens,box in cases:
        with stage('sparse-bound',bound=label):
            raw=sp.Poly(expr.subs(sub,simultaneous=True),*gens);p,powers=strip(raw)
            restored=p
            for x,n in zip(gens,powers):restored*=sp.Poly(x,*gens)**n
            assert restored==raw
            b=coefficients(p,box)
            assert positive(b,[(0,1,2)]*3),'Bound unresolved: '+label
            assert not positive(-b,[(0,1,2)]*3),'False reverse bound accepted'
            records.append({'bound':label,'polynomial':encode(p),'removed_positive_variable_powers':powers,
                            'box':[[str(a),str(b)] for a,b in box],'min_coefficient':str(b.min())})
    return {'status':'verified sparse remainder bounds',
            'domain':'0<q<=5/256, 0<d<=3/256, 255/256<=h<1, feasible affine global winner',
            'conclusion':'d<q and 0<1-h<q^2',
            'proof':'If q<=d, set u=q/d and f=1-h; negative weak feasibility is certified. Then if q^2<=f, set v=sqrt(f), u=q/v, y=d/q; a strictly positive axis-gap numerator is certified. Only positive factors are removed, with upper faces included.',
            'records':records,'false_reverse_bounds_rejected':True,
            'input_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-sparse-bounds-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED d<q and 1-h<q^2',flush=True)
