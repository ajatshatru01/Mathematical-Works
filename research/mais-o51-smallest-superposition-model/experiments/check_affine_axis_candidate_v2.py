"""Filter the axis-tangent candidate and exclude a finite neighborhood globally."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode
from integer_bernstein_cover import coefficients
from progress_log import stage

def run():
    source=ROOT/'experiments/output/affine-axis-fold-tangent-v1.json';j=json.loads(source.read_text())
    n=decode(j['numerator']);q,h=n.gens;interval=list(map(sp.Rational,j['interior_resultant_roots'][0][:2]))
    with stage('physical-candidate-root-filter'):
        for hh in (sp.Rational(58,100),sp.Rational(59,100)):
            p=sp.Poly(n.as_expr().subs(h,hh),q)
            b=coefficients(p,[interval]);assert b.min()>0 or b.max()<0
            if hh==sp.Rational(58,100):left=1 if b.min()>0 else -1
            else:right=1 if b.min()>0 else -1
        assert left==-right
        assert sp.Rational(918,1000)<interval[0]<interval[1]<sp.Rational(919,1000)
    gap_source=ROOT/'experiments/output/affine-axis-gap-saturation-v2.json';gaps=json.loads(gap_source.read_text())
    gap=decode(next(r for r in gaps['records'] if r['case']=='axis1')['necessary_nonpositive'])
    box=[(sp.Rational(918,1000),sp.Rational(919,1000)),(0,sp.Rational(3,256)),(sp.Rational(58,100),sp.Rational(59,100))]
    with stage('uniform-global-axis-comparison'):
        b=coefficients(gap,box)
        assert b.min()>0,'Unresolved Bernstein comparison; no exclusion established'
        assert not (-b).min()>0,'False reverse inequality accepted'
    return {'status':'verified finite-box exclusion by exact axis comparison',
            'box_q_d_h':[[str(a),str(b)] for a,b in box],
            'candidate_q_interval':list(map(str,interval)),
            'candidate_h_interval':['29/50','59/100'],
            'candidate_root_filtered_to_physical_bias':True,
            'bernstein_min_scaled':str(b.min()),'false_reverse_comparison_rejected':True,
            'scope':'No singular affine global winner in this box, assuming the verified fold and axis-comparison reductions; the candidate is not a global-winner exception.',
            'tangent_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'gap_sha256':hashlib.sha256(gap_source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-axis-candidate-exclusion-v2.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED candidate neighborhood excluded by axis optimum',flush=True)
