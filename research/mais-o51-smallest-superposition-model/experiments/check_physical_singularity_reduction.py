"""Exact local regularity and Hessian reduction; no global absence claim."""
import hashlib,json,sys,platform
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from unified_loss import chamber_loss
from algebraic_candidates import S,I,lam,a,t,b1,b2,critical_system
from progress_log import stage

def zero(expr):
    if sp.cancel(expr)!=0:raise ValueError('False identity')

def verify():
    jets=0;coordinates=(a,t,b1,b2)
    with stage('positive-bias-physical-interface-second-jets'):
        for corner,knot in ((2,t),(3,t-a)):
            code=list('++++');code[corner]='-'
            difference=chamber_loss(S,a,-t,b1,'++++')-chamber_loss(S,a,-t,b1,''.join(code))
            for v in (a,t,b1):
                for z in (a,t,b1):zero(sp.diff(difference,v,z).subs(b1,knot));jets+=1
        # C2 is NOT claimed at the atom's b=0 seam: this negative control must fail.
        difference=chamber_loss(S,a,-t,b1,'++++')-chamber_loss(S,a,-t,b1,'-+++')
        assert sp.cancel(sp.diff(difference,b1,2).subs(b1,0))!=0
    checked=0
    for code in ('++--','++-+','++++'):
        with stage('physical-hessian-stationary-congruence',weak_chamber=code):
            data=critical_system(-1,'++-+',code);N,D=data['numerator'],data['denominator'];J=N/D
            residual=[D*sp.diff(N,v)-N*sp.diff(D,v) for v in coordinates]
            # Exact identity away from stationarity; residual terms vanish at every winner.
            for i,v in enumerate(coordinates):
                for j,z in enumerate(coordinates):
                    P=D*sp.diff(N,v,z)-N*sp.diff(D,v,z)
                    zero(D**3*sp.diff(J,v,z)-D*P+residual[i]*sp.diff(D,z)+residual[j]*sp.diff(D,v))
                    checked+=1
    # Singularity alone does not imply a continuum, even for a strict minimum.
    x,y=sp.symbols('x y');isolated=x**4+y*y
    assert sp.hessian(isolated,(x,y)).subs({x:0,y:0}).det()==0
    assert sp.solve([sp.diff(isolated,x),sp.diff(isolated,y)],(x,y))==[(0,0)]
    paths=[Path(__file__),ROOT/'algebraic/unified_loss.py',ROOT/'experiments/algebraic_candidates.py']
    return {'status':'verified exact singularity reduction','second_jet_identities':jets,
            'hessian_identities':checked,'false_global_C2_at_zero_bias_rejected':True,
            'isolated_singular_minimum_counterexample':'x^4+y^2',
            'scope':'Positive-bias non-axis winners are C2; continuum implies a singular physical winner. Does not establish model-wide absence or occurrence.',
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
            'python':platform.python_version(),'sympy':sp.__version__}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=ROOT/'certificates/physical-singularity-reduction-v1.json'
    if p.exists():raise RuntimeError('Fresh report required')
    p.write_text(json.dumps(verify(),indent=2)+'\n');print('VERIFIED physical singularity reduction',flush=True)
