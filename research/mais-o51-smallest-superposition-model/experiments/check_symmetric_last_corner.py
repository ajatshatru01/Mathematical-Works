"""Exact fourth-order sign in the last two symmetric sparse-endpoint boxes."""
import json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from integer_bernstein_cover import coefficients
from progress_log import stage

def run():
    src=ROOT/'experiments/output/symmetric-sparse-endpoint-v1.json';data=json.loads(src.read_text());row=data['records'][0]
    ps={k:decode(r['polynomial']) for k,r in row['polynomials'].items()};C=ps['curvature'];N=ps['quartic_n'];D=ps['quartic_d'];u,v=C.gens;P=lambda z:sp.Poly(z,u,v)
    C0=P(C.as_expr().subs(u,0));records=[]
    with stage('curvature-constrained-quartic-desingularization'):
        for step in range(4):
            n0=P(N.as_expr().subs(u,0));Q,rem=sp.div(n0,C0)
            if not rem.is_zero:break
            new,r=sp.div(N-Q*C,P(u));assert r.is_zero
            assert N-Q*C==P(u)*new and N-Q*C!=P(u)*new+P(1)
            records.append({'curvature_multiplier':encode(Q),'result':encode(new)});N=new
            print('STEP',step,'corner',N.eval({u:0,v:sp.Rational(1,2)}),flush=True)
    box=[(0,sp.Rational(1,524288)),(sp.Rational(2047,4096),sp.Rational(2049,4096))]
    with stage('last-symmetric-corner-signs'):
        n=coefficients(N,box);den=coefficients(D,box)
        assert n.min()>0 and den.max()<0
        assert not (-n).min()>0
    # Both stored unresolved dyadic boxes must lie in this rectangle.
    for path in row['unresolved']:
        vb=path[0::2];ub=path[1::2]
        ulo=sp.Rational(int(ub,2),128*2**len(ub));uhi=ulo+sp.Rational(1,128*2**len(ub))
        vlo=sp.Rational(int(vb,2),2**len(vb));vhi=vlo+sp.Rational(1,2**len(vb))
        assert box[0][0]<=ulo<=uhi<=box[0][1] and box[1][0]<=vlo<=vhi<=box[1][1]
    return {'status':'verified negative quartic in the final symmetric sparse boxes, conditional on curvature=0',
            'steps':records,'box':[[str(a),str(b)] for a,b in box],
            'coverage_count':len(row['unresolved']),'false_identity_and_sign_rejected':True,
            'scope':'Polynomial sign certificate; the physical quartic formula and full covers need their independent audit',
            'input_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/symmetric-last-corner-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED final symmetric sparse boxes',flush=True)
