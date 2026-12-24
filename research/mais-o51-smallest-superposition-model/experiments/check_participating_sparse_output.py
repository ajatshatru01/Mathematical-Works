"""Focused actual-model sparse winner and feature-swap reconstruction test."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from mais_classify_v2 import point
from exact_root_input import decode
from unified_loss import exact_loss
from progress_log import stage

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/participating-sparse-output-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    q=sp.Rational(1,2**60);S=1-q;results=[]
    for label,I,L in [('normalized',q,q*q/10),('dual',1/q,q/10)]:
        with stage('sparse-actual-model',case=label):
            report=point(list(map(str,(S,I,L))),ROOT/'experiments/output/unused-sparse-checkpoint.json')
            root=report['shape_root'];variables=decode(root['equations'][0]).gens
            center=[(sp.Rational(a)+sp.Rational(b))/2 for a,b in root['box']];sub=dict(zip(variables,center))
            def val(r):return decode(r['numerator']).as_expr().subs(sub)/decode(r['denominator']).as_expr().subs(sub)
            row=report['winning_orbits'][0];a,c=map(val,row['squared_weights']);b,e=map(val,row['biases'])
            interference=-sp.sqrt(a*c);assert interference.is_Rational
            original=exact_loss(S,a,interference,b)+I*exact_loss(S,c,interference,e)+2*L*a*c
            assert original==val(report['minimum_loss'])
            assert row['physical_chambers']==(['++-+','++--'] if label=='normalized' else ['++--','++-+'])
            assert report['configurations']==2 and report['false_displaced_root_rejected']
            assert original<min(1,I)*(q/3-q*q/4)
            results.append(report)
    assert results[0]['shape_root']==results[1]['shape_root']
    report={'status':'verified','scope':'Two actual participating sparse point classifications, duality, original objective correspondence and false-root rejection; global exclusion inherited from the pinned all-rays theorem','results':results,
            'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/certified_sparse_point.py',ROOT/'solver/mais_classify_v2.py']}}
    output.write_text(json.dumps(report,indent=2)+'\n')
    print('VERIFIED participating sparse point and dual',flush=True)
