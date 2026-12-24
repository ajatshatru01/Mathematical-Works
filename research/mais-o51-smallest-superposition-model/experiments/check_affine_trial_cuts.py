"""Original-loss check of feasible symmetric trial cuts and exact restoration."""
import json,sys,hashlib
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from exact_root_input import decode
from unified_loss import chamber_loss,exact_loss
from progress_log import stage

def verify():
    src=ROOT/'experiments/output/affine-competitor-cuts-v1.json';cut=json.loads(src.read_text())
    mp=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';data=json.loads(mp.read_text())
    assert hashlib.sha256(mp.read_bytes()).hexdigest()==cut['input_sha256']
    maps={k:tuple(map(decode,v)) for k,v in data['rational_maps'].items()};q,d,h=maps['value'][0].gens
    r,w,lam=sp.symbols('r w lam');checked=[]
    for record in cut['records']:
        with stage('independent-original-trial',divisor=record['divisor']):
            As,Bs=map(decode,(record['trial_A'],record['trial_B']));H=q/record['divisor']
            loss=sp.Poly(sp.cancel((1+w)*chamber_loss(1-q,r,-r,r*H,'++-+')+2*lam*r*r),r)
            assert sp.cancel(loss.nth(0)-(1+w)*q/3)==0
            assert sp.cancel(loss.nth(1)+2*(1+w)*Bs.as_expr())==0
            assert sp.cancel(loss.nth(2)-(1+w)*As.as_expr()-2*lam)==0
            wp,cp=(-p for p in maps['importance']);up,lp=(-p for p in maps['penalty']);nv,dv=maps['value']
            P=lambda z:sp.Poly(z,q,d,h)
            tn=(cp+wp)*As*lp+2*up*cp
            raw=nv*cp*tn-dv*((cp+wp)*P(q/3)*tn-(cp+wp)**2*Bs**2*lp)
            restored=decode(record['polynomial'])
            for f in record['removed_positive_factors']:restored*=decode(f['factor'])**f['exponent']
            assert restored==raw and -restored!=raw
            sub={q:sp.Rational(39,512),d:sp.Rational(15,512),h:sp.Rational(511,512)}
            def value(name):a,b=maps[name];return a.eval(sub)/b.eval(sub)
            I,L,rho=value('importance'),value('penalty'),value('scale');assert I>0 and L>0 and rho>0
            S=1-sub[q];dd=sub[d];strong=rho*dd*(1-sub[h]);weak=sub[q]*(1-rho*dd*dd+rho*dd)/2
            assert weak>rho*dd
            original=exact_loss(S,rho,-rho*dd,strong)+I*exact_loss(S,rho*dd*dd,-rho*dd,weak)+2*L*rho*rho*dd*dd
            assert original==value('value')
            tr=(1+I)*Bs.eval(sub)/((1+I)*As.eval(sub)+2*L);assert tr>0
            trial=(1+I)*exact_loss(S,tr,-tr,tr*H.subs(sub))+2*L*tr*tr
            comparison=raw.eval(sub)/(dv.eval(sub)*cp.eval(sub)*tn.eval(sub))
            assert original-trial==comparison and original-trial!=comparison+1
            assert all(decode(f['factor']).eval(sub)>0 for f in record['removed_positive_factors'])
            checked.append({'divisor':record['divisor'],'original_objective_identity':True,'trial_objective_identity':True,
                            'restored_comparison_identity':True,'false_sign_and_value_rejected':True})
    return {'status':'verified trial identities and exact original-loss cross-check',
            'scope':'Symbolic trial coefficient/comparison restoration plus one exact physical cross-check for each cut; no completed singularity exclusion',
            'records':checked,'cut_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    p=ROOT/'certificates/affine-trial-cut-check-v1.json'
    if p.exists():raise RuntimeError('Fresh output required')
    p.write_text(json.dumps(verify(),indent=2)+'\n');print('VERIFIED independent feasible-trial comparisons',flush=True)
