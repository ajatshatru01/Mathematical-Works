"""Exact limiting obstruction in the chart d=q*y, 1-h=q^2*z."""
import hashlib,json,sys
from pathlib import Path
from math import comb
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from progress_log import stage

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';data=json.loads(source.read_text())
    maps={k:tuple(map(decode,v)) for k,v in data['rational_maps'].items()}
    F=max((decode(r['polynomial']) for r in data['fold_factors']),key=lambda p:p.total_degree())
    q,d,h=F.gens;y,z,x=sp.symbols('y z x')
    tests={'importance_num':(maps['importance'][0],2,-6*(8*z-1)),
           'importance_den':(maps['importance'][1],2,-24*y),
           'weak':(maps['weak_feasibility'][0],2,(1-2*y)/2),
           'axis1_num':(maps['axis_gap_1'][0],3,-6*(4*y-8*z+1)),
           'axis2_num':(maps['axis_gap_2'][0],7,-18*y*y*(8*y*z-2*y-16*z*z+10*z-1)),
           'fold':(F,4,648*(256*z*z-128*y*z+28*y-136*z+13))}
    records=[]
    for name,(p,order,expected) in tests.items():
        with stage('double-boundary-leading-coefficient',polynomial=name):
            coeff={}
            for (i,j,k),c in p.terms():
                for ell in range(k+1):
                    key=(i+j+2*ell,j,ell);coeff[key]=coeff.get(key,0)+c*comb(k,ell)*(-1)**ell
            transformed=sp.Poly.from_dict(coeff,(q,y,z))
            independent=sp.Poly(p.as_expr().subs({d:q*y,h:1-q*q*z},simultaneous=True),q,y,z)
            assert independent==transformed
            quotient,remainder=sp.div(transformed,sp.Poly(q**order,q,y,z));assert remainder.is_zero
            leading=sp.Poly(quotient.as_expr().subs(q,0),y,z)
            assert leading==sp.Poly(expected,y,z)
            records.append({'polynomial':name,'q_order':order,'leading':encode(leading)})
    T=4*x*x-9*x-16*x*y+12*y
    P=-x*x+3*x+4*x*y-4*y
    assert sp.expand((3-4*x)*P-(x-1)*T)==-2*x*x
    assert sp.expand((3-4*x)*P-(x-1)*T)!=2*x*x
    return {'status':'verified limiting polynomial identities and exclusion argument',
            'chart':'d=q*y; 1-h=q^2*z; x=8*z-1',
            'limiting_conditions':'0<y<=1/2, 0<x<=4*y, T=0, P>=0',
            'proof':'x<=2. For x>=3/4, T=x*(4*x-9)+4*y*(3-4*x)<0. Hence x<3/4. The identity (3-4*x)*P-(x-1)*T=-2*x^2 contradicts P>=0 and T=0.',
            'scope':'Excludes finite limiting shapes with y>0 and x>0 in this chart. Does not prove a uniform finite-q exclusion. x=0 forces y=0 in the closed limiting system; that degenerate corner and unbounded scaled coordinates remain separate.',
            'records':records,'false_identity_sign_rejected':True,
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-double-boundary-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED limiting affine obstruction; finite-q remainder open',flush=True)
