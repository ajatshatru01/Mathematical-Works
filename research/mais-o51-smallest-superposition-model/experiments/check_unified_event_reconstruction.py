"""Independent exact rational-center correspondence checks, not root feasibility.

Global root existence and exclusions remain obligations of the event certificate.
The chamber polynomial is evaluated at the center even on an activation seam.
"""
import copy, hashlib, json, sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from exact_root_input import decode
from unified_loss import chamber_loss
from progress_log import stage

def check(report):
    root=report['event_root']; variables=decode(root['equations'][0]).gens
    center=[(sp.Rational(a)+sp.Rational(b))/2 for a,b in root['box']]
    sub=dict(zip(variables,center))
    assert report['parameters']['penalty']['coordinate']==len(variables)-1
    assert root['coordinate']==len(variables)-1
    def value(record):
        n,den=decode(record['numerator']),decode(record['denominator'])
        assert n.gens==den.gens==variables
        denominator=den.as_expr().subs(sub)
        assert denominator!=0
        return n.as_expr().subs(sub)/denominator
    S,I=map(sp.Rational,(report['parameters']['S'],report['parameters']['I']))
    rows=report['winning_orbits']
    assert report['nonaxis_orbits']==len(rows)
    assert report['configurations']==2*len(rows) and report['axes']==[]
    for row in rows:
        a,c=map(value,row['squared_weights']); b,e=map(value,row['biases'])
        assert a>0 and c>0 and b>0 and e>0
        signs=row['weight_sign_representative']; assert sorted(signs)==[-1,1]
        assert row['include_simultaneous_weight_reversal'] is True
        z=signs[0]*signs[1]*sp.sqrt(a*c)
        assert z.is_Rational
        loss=chamber_loss(S,a,z,b,row['physical_chambers'][0])+I*chamber_loss(S,c,z,e,row['physical_chambers'][1])+2*center[-1]*a*c
        assert loss==value(row['minimum_loss'])
        assert row['strong_feature']==(1 if a>c else 2)
    assert value(report['minimum_loss'])==value(rows[0]['minimum_loss'])
    return len(rows)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    results=[]
    for name in ('unified-low-exchange-v1','unified-activation-v1'):
        path=ROOT/'certificates'/f'{name}.json'; report=json.loads(path.read_text())
        with stage('independent-event-reconstruction',case=name):count=check(report)
        controls=[]
        for mutation in ('same_sign','wrong_count','wrong_penalty_coordinate','wrong_loss'):
            bad=copy.deepcopy(report)
            if mutation=='same_sign':bad['winning_orbits'][0]['weight_sign_representative']=[1,1]
            elif mutation=='wrong_count':bad['configurations']+=2
            elif mutation=='wrong_penalty_coordinate':bad['parameters']['penalty']['coordinate']=0
            else:bad['winning_orbits'][0]['minimum_loss']['numerator']['terms'][0][1]='0'
            try:check(bad)
            except AssertionError:controls.append(mutation)
            else:raise AssertionError('Accepted corruption: '+mutation)
        results.append({'input':path.name,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'orbits':count,'rejected_corruptions':controls})
    output=ROOT/'certificates/unified-event-reconstruction-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    output.write_text(json.dumps({'status':'verified','scope':'Exact rational-center original-objective correspondence and serialization controls; not an independent root or global exclusion proof','results':results,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},indent=2)+'\n')
    print('VERIFIED two event reconstructions; eight corruptions rejected',flush=True)
