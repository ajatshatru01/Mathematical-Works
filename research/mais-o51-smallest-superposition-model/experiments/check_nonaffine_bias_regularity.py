"""Verify exact positive-bias curvature/implicit-coordinate identities."""
import json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from check_unequal_stationary_maps import maps,s,d,f,g
from unified_loss import chamber_loss
from progress_log import stage

def run():
    aa,tt,bb=sp.symbols('physical_alpha physical_t physical_bias');rows=[]
    for code in ('++--','++-+'):
        with stage('nonaffine-implicit-bias-identity',chamber=code):
            z=maps(code);rho=z['N']/z['D'];beta=d*(1-d)*g if code=='++--' else d*(1-d+d*g)
            F=chamber_loss(s,aa,-tt,bb,code);at={aa:rho*d*d,tt:rho*d,bb:rho*beta}
            Fb=sp.cancel(sp.diff(F,bb).subs(at,simultaneous=True));Fbb=sp.cancel(sp.diff(F,bb,2).subs(at,simultaneous=True))
            assert sp.cancel(z['E']-z['D']*Fb)==0
            assert sp.cancel(sp.diff(z['E'],g)-z['N']*sp.diff(beta,g)*Fbb)==0
            assert sp.cancel(sp.diff(z['E'],g)+z['N']*sp.diff(beta,g)*Fbb)!=0
            rows.append({'chamber':code,'bias_scale_derivative':str(sp.diff(beta,g)),'identities_verified':True})
    import check_symmetric_family as sf
    rv=sf.r.subs({sf.s:sp.Rational(1,2),sf.h:sp.Rational(1,2)})
    scalar=chamber_loss(sp.Rational(1,2),aa,-tt,bb,'++-+');at={aa:rv,tt:rv,bb:rv/2}
    assert sp.cancel(sp.diff(scalar,bb).subs(at))==0
    curvature=sp.cancel(sp.diff(scalar,bb,2).subs(at));assert 1<curvature<2
    return {'status':'verified regularity identities with analytic positive-curvature dependency',
            'bound':'At every positive nondead stationary opposite-sign bias, F_bb=2S+2(1-S)/t*(h(b)-h(b-t))>2S',
            'dependency':'results/directive-foundations-2026-11-28.md B2: h(b)>0>=h(b-t), and h_prime(b)=1 for b>0',
            'consequence':'E_g=N*beta_g*F_bb>0 for mixed 0<d<1 and common 0<d<=1, including their positive-bias activation interfaces',
            'rows':rows,'false_derivative_sign_rejected':True,'false_bound_Fbb_ge_2_rejected':str(curvature),
            'scope':'Eliminates bias-coordinate singularity. Does not exclude singular weight Schur complements or continuous global fibers in remaining chambers.',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/nonaffine-bias-regularity-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED nonaffine bias manifold regularity',flush=True)
