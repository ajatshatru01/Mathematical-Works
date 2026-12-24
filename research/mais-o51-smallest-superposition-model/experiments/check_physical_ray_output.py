"""Actual axis-region ray, algebraic prefix and two chamber identity checks."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from critical_graph_ray import summarize,lam,V,sign,a,t,b1,b2
from exact_graph_cells_v2 import decompose,fiber_summary
from exact_event_cells import atom,both,either
from threshold_cells import rational
from unified_loss import chamber_loss
from algebraic_candidates import critical_system,S,I
from progress_log import stage

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/physical-ray-output-controls-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    with stage('actual-equal-importance-axis-ray'):
        variance=sp.Rational(5,48);mu=sp.Rational(1,4)
        formula=both(atom(lam-variance,'>='),atom(V-variance),atom(sign),atom(t),either(
            both(atom(a-1),atom(b1),atom(b2-mu)),both(atom(a),atom(b1-mu),atom(b2))))
        bundle=decompose(formula,(lam,V,sign,a,t,b1,b2));ray=summarize(bundle)
        assert len(ray)==2 and all(row['configurations']==4 and row['axis_configurations']==4 and row['nonaxis_orbits']==0 for row in ray)
        assert ray[0]['penalty_is_section'] and not ray[1]['penalty_is_section']
    with stage('algebraic-fixed-prefix'):
        c,l,x=sp.symbols('fixed_coefficient ray_parameter root')
        algebraic=decompose(atom(x*x-c),(c,l,x),(rational(2).root(2),))
        summary=fiber_summary(algebraic,1)
        assert len(summary)==1 and summary[0]['count']==2 and summary[0]['dimension']==0
    identities=[]
    for codes in (('++-+','++--'),('++-+','++++')):
        with stage('independent-physical-chamber-identity',codes=codes):
            data=critical_system(-1,*codes);N,D=data['numerator'],data['denominator']
            original=chamber_loss(S,a,-t,b1,codes[0])+I*chamber_loss(S,t*t/a,-t,b2,codes[1])+2*lam*t*t
            assert sp.cancel(N/D-original)==0
            assert all(sp.cancel(mult*D*sp.diff(original,var)-eq)==0 for mult,var,eq in zip((a,t,1,1),(a,t,b1,b2),data['equations']))
            identities.append(list(codes))
    output.write_text(json.dumps({'status':'verified focused physical output checks','axis_ray':ray,'axis_proof_dependency':'Global axis-bound theorem at S=1/2,I=1,lambda>=5/48; this test does not rerun unrestricted competition.',
        'algebraic_prefix_fiber_count':2,'original_objective_identities':identities,
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/critical_graph_ray.py',ROOT/'solver/exact_graph_cells_v2.py']}},indent=2)+'\n')
    print('VERIFIED physical ray counts, algebraic prefix and objective identities',flush=True)
