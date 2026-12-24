"""Verify the fold's exact sparse-corner scaling; no neighborhood exclusion."""
import hashlib,json,sys
from pathlib import Path
from math import comb
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from progress_log import stage

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    data=json.loads(source.read_text());F=max((decode(r['polynomial']) for r in data['fold_factors']),key=lambda p:p.total_degree())
    q,d,h=F.gens;z=sp.Symbol('z');coeff={}
    with stage('exact-sparse-corner-scaling'):
        for (i,j,k),c in F.terms():
            for ell in range(k+1):
                key=(i+ell,j,ell);coeff[key]=coeff.get(key,0)+c*comb(k,ell)*(-1)**ell
        transformed=sp.Poly.from_dict(coeff,(q,d,z))
        independent=sp.Poly(F.as_expr().subs(h,1-q*z),q,d,z)
        assert transformed==independent
        scaled,remainder=sp.div(transformed,sp.Poly(q*q,q,d,z));assert remainder.is_zero
        limit=sp.Poly(scaled.as_expr().subs(q,0),d,z)
        assert limit==sp.Poly(82944*z*(2*z-d),d,z)
        assert limit!=sp.Poly(82944*z*(2*z+d),d,z)
    return {'status':'verified exact boundary scaling identity',
            'identity':'F(q,d,1-q*z)=q^2*G(q,d,z); G(0,d,z)=82944*z*(2*z-d)',
            'scope':'For bounded scaled bias z only. Leading boundary zeros z=0 and z=d/2 require separate analysis; no interior exclusion follows.',
            'scaled_polynomial':encode(scaled),'false_leading_sign_rejected':True,
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-boundary-scaling-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED exact sparse-corner scaling',flush=True)
