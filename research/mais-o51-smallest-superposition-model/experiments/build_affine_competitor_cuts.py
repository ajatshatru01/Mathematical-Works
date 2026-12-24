"""Exact feasible symmetric trial cuts for reduced affine stationary shapes."""
import json,sys,hashlib
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from check_unequal_stationary_maps import maps,s,d as old_d,f as old_f
from progress_log import stage

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';data=json.loads(source.read_text())
    m={k:tuple(map(decode,v)) for k,v in data['rational_maps'].items()};q,d,h=m['scale'][0].gens;P=lambda z:sp.Poly(z,q,d,h)
    wp,cp=(-p for p in m['importance']);up,lp=(-p for p in m['penalty']);nv,dv=m['value']
    H9=next(decode(r['polynomial']) for r in data['fold_factors'] if decode(r['polynomial']).total_degree()==9)
    D=m['scale'][1];z=maps('++-+');records=[]
    for divisor in (4,2):
        with stage('feasible-trial-cut',normalized_bias_divisor=divisor):
            As=P(sp.cancel(z['A1'].subs({s:1-q,old_d:1,old_f:q/divisor})))
            Bs=P(sp.cancel(z['B1'].subs({s:1-q,old_d:1,old_f:q/divisor})))
            tn=(cp+wp)*As*lp+2*up*cp
            jn=(cp+wp)*P(q/3)*tn-(cp+wp)**2*Bs**2*lp
            raw=nv*cp*tn-dv*jn
            reduced=raw;removed=[]
            for factor in (P(q),P(d),P(h),P(1-q),P(1-d),P(1-h),P(4-3*q),H9,D):
                exponent=0
                while not reduced.is_zero:
                    quotient,remainder=sp.div(reduced,factor)
                    if not remainder.is_zero:break
                    reduced=quotient;exponent+=1
                if exponent:removed.append({'factor':encode(factor),'exponent':exponent})
            restored=reduced
            for r in removed:restored*=decode(r['factor'])**r['exponent']
            assert restored==raw
            records.append({'divisor':divisor,'polynomial':encode(reduced),'removed_positive_factors':removed,
                            'trial_A':encode(As),'trial_B':encode(Bs),
                            'comparison':'polynomial>0 implies candidate value exceeds feasible scale-optimized symmetric trial; all removed factors and comparison denominators are positive on admissible winners'})
            print('CUT',divisor,reduced.degree_list(),len(reduced.terms()),flush=True)
    return {'status':'verified polynomial comparison construction; no cover claim','records':records,
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    out=ROOT/'experiments/output/affine-competitor-cuts-v1.json'
    if out.exists():raise RuntimeError('Fresh output required')
    out.write_text(json.dumps(run(),indent=2)+'\n')
