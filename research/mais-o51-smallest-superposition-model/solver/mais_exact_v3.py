"""Model-specific exact MAIS-O51 point classification entry point.

Rational and real-algebraic inputs use the selector's root-index syntax.
Generic certificates are generated afresh; no known-ray answer is dispatched.
"""
import argparse,json,hashlib,platform
from pathlib import Path
import z3
import numpy as np
from critical_value_selector import real_input,number
from inverse_critical_selector_v2 import select as inverse_select
from certified_point_v3 import certify
from progress_log import stage,emit

def point(arguments,checkpoint,backend='auto'):
    parsed=[real_input(x) for x in arguments]
    if any(n is None for _,n in parsed):raise ValueError('Fixed exact inputs required')
    S,I,L=[number(n) for _,n in parsed]
    if not z3.is_true(z3.simplify(z3.And(S>0,S<1,I>0,L>0))):raise ValueError('Invalid domain')
    q=z3.simplify(1-S);v=z3.simplify(q/3-q*q/4);axis=z3.simplify(z3.If(I<1,I,1)*v)
    if z3.is_true(z3.simplify(L>=axis)):
        axes=[]
        for feature,condition in ((1,I<=1),(2,I>=1)):
            if z3.is_true(z3.simplify(condition)):
                for sign in (-1,1):axes.append({'weights':[str(sign),'0'] if feature==1 else ['0',str(sign)],
                                               'biases':['0',(q/2).sexpr()] if feature==1 else [(q/2).sexpr(),'0']})
        return {'status':'verified exact point classification','backend':'global axis-bound theorem',
                'parameters':arguments,'minimum_loss':axis.sexpr(),'configurations':len(axes),'axes':axes,'nonaxis_orbits':0}
    if backend in ('auto','certificate') and all(p is not None for p,_ in parsed):
        try:
            with stage('fresh-point-certificate'):result=certify(*[p for p,_ in parsed])
        except (ValueError,np.linalg.LinAlgError) as error:
            emit('certificate_frontend_unresolved',reason=str(error))
            if backend=='certificate':raise
            print('Certificate front end unresolved; using exact critical-value selector:',error,flush=True)
        else:
            result['backend']='fresh exact global exclusion and root certificate'
            result['nonaxis_orbits']=1;result['axes']=[]
            result['reconstruction']='Let rho be the scale_expression at the unique shape_root. In strong/weak order weights are (+sqrt(rho),-d*sqrt(rho)); include simultaneous reversal. Strong bias is rho*d*f. Weak bias is rho*d*(1-d)*g for ++--, rho*d*(1-d+d*g) for ++-+, q*(1-rho*d^2+rho*d)/2 for ++++. Swap coordinates when strong_feature=2.'
            return result
    with stage('inverse-critical-value-backend'):return inverse_select(arguments,checkpoint)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for x in ('S','I','penalty'):p.add_argument(x)
    p.add_argument('--backend',choices=('auto','certificate','inverse'),default='auto')
    p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('MAIS-exact-point'):
        result=point([args.S,args.I,args.penalty],args.checkpoint,args.backend)
        result.update(python=platform.python_version(),z3_version=z3.get_version_string())
        files=[Path(__file__).with_name(n) for n in ('mais_exact_v3.py','critical_value_selector.py','inverse_critical_selector_v2.py','certified_point_v3.py','algebraic_fiber_v2.py','exact_real_decision.py')]
        result['source_hashes']={str(x.name):hashlib.sha256(x.read_bytes()).hexdigest() for x in files}
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED exact MAIS point',args.report,flush=True)
