"""Exact original-integral, interface and all-72 stationary-system audit."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
from algebraic_candidates import S,I,lam,a,t,b1,b2,chamber_F,all_codes,critical_system,POSITIVE_CODES,NEGATIVE_CODES
from unified_loss import chamber_loss
from progress_log import stage,emit

def zero(expr):
    if sp.cancel(expr)!=0:raise ValueError('False polynomial identity')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/completeness-model-correspondence-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    counts={'scalar_identities':0,'interface_jets':0,'stationary_systems':0}
    for sign,codes in ((1,POSITIVE_CODES),(-1,NEGATIVE_CODES)):
        for code in codes:
            with stage('audit-original-scalar-integral',sign=sign,chamber=code):
                zero(chamber_F(S,a,sign*t,b1,code)-chamber_loss(S,a,sign*t,b1,code))
                counts['scalar_identities']+=1
        for j,knot in enumerate((0,-a,-sign*t,-a-sign*t)):
            with stage('audit-interface-first-jet',sign=sign,corner=j):
                changed=list('++++');changed[j]='-'
                difference=chamber_loss(S,a,sign*t,b1,'++++')-chamber_loss(S,a,sign*t,b1,''.join(changed))
                for expression in (difference,*(sp.diff(difference,v) for v in (a,t,b1))):zero(expression.subs(b1,knot))
                counts['interface_jets']+=1
    for n,(sign,c1,c2) in enumerate(all_codes(),1):
        with stage('audit-complete-stationary-system',completed=n-1,total=72,sign=sign,chambers=[c1,c2]):
            data=critical_system(sign,c1,c2);N,D=data['numerator'],data['denominator']
            zero(D-12*a**3*t**5)
            sp.Poly(N,S,I,lam,a,t,b1,b2,domain=sp.QQ)
            original=chamber_loss(S,a,sign*t,b1,c1)+I*chamber_loss(S,t*t/a,sign*t,b2,c2)+2*lam*t*t
            zero(N-D*original)
            for variable,multiplier,equation in zip((a,t,b1,b2),(a,t,1,1),data['equations']):zero(multiplier*D*sp.diff(original,variable)-equation)
            counts['stationary_systems']+=1
    try:zero(sp.Integer(1))
    except ValueError:pass
    else:raise AssertionError('False identity accepted')
    output.write_text(json.dumps({'status':'verified exact model correspondence','counts':counts,'false_identity_rejected':True,
        'scope':'Identities for all parameter symbols; no numerical sampling. Global existence and axis optimality are imported analytic theorems.',
        'source_hashes':{str(p.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'experiments/algebraic_candidates.py',ROOT/'algebraic/unified_loss.py']}},indent=2)+'\n')
    print('VERIFIED all original-objective, C1-interface and 72 stationary-system identities',flush=True)
