"""Unified exact point, isolated-root and freshly certified event inputs.

Event mode verifies all global exclusions afresh. Singular isolated parameter
inputs use exact fiber geometry, not a nonsingular contraction assumption.
"""
import argparse,hashlib,json,platform,sys
from pathlib import Path
import sympy as sp
import z3
from mais_exact_v3 import point as existing_point
from certified_event_v2 import certify,systems,s,d,f,g,ell,importance,ROOT
from exact_root_input import encode,resolve
from critical_value_selector import real_input,number
from progress_log import stage


def point(arguments,checkpoint,backend='auto'):
    parsed=[real_input(x) for x in arguments]
    if any(n is None for _,n in parsed):raise ValueError('Fixed exact inputs required')
    S,I,L=[number(n) for _,n in parsed]
    if not z3.is_true(z3.simplify(z3.And(S>0,S<1,I>0,L>0))):raise ValueError('Invalid parameter domain')
    q=z3.simplify(1-S);v=z3.simplify(q/3-q*q/4)
    normalized=z3.simplify(z3.If(I<=1,I,1/I))
    bound=z3.simplify(q*q*(1-z3.Sqrt(2)/9)/(54*v))
    if z3.is_true(z3.simplify(z3.And(normalized<=z3.RealVal('1/4'),normalized<=bound))):
        first=z3.is_true(z3.simplify(I<1));mu=z3.simplify(q/2).sexpr()
        axes=[{'weights':[str(sign),'0'] if first else ['0',str(sign)],
               'biases':['0',mu] if first else [mu,'0']} for sign in (-1,1)]
        return {'status':'verified exact point classification','backend':'explicit participation lower-bound theorem',
                'parameters':arguments,'minimum_loss':z3.simplify(z3.If(I<1,I,1)*v).sexpr(),
                'axes':axes,'nonaxis_orbits':0,'configurations':2,'disappearance_threshold':'0',
                'proof_dependency':'results/milestone-5-unequal-participation.md'}
    return existing_point(arguments,checkpoint,backend)


def rational_function(expression,variables):
    n,den=sp.fraction(sp.cancel(expression))
    return {'numerator':encode(sp.Poly(n,*variables)),'denominator':encode(sp.Poly(den,*variables))}


def event(proposal,checkpoint):
    proof=certify(proposal,checkpoint)
    S,I=map(sp.Rational,proof['parameters']);kind=proposal['kind'];shape=(d,f,g)
    rows={key:tuple(sp.Poly(p.as_expr().subs({s:S,importance:I}),d,f,g,ell) for p in row) for key,row in systems().items()}
    center=list(map(sp.Rational,proposal['center']));radius=sp.Rational(proposal['radius'])
    variables=tuple(sp.symbols('event_x0:'+str(len(center)-1)))+(ell,) if kind=='tie' else (d,f,ell)
    joint=[];orbits=[];values=[];offset=0
    for index,branch in enumerate(proposal['branches']):
        key=(branch['orientation'],branch['weak_chamber']);active=shape[:2] if key[1]=='++++' else shape
        K,T,B=rows[key];eq=[2*B.diff(x)*T-B*T.diff(x) for x in active]
        if kind=='tie':sub=dict(zip(active,variables[offset:offset+len(active)]));offset+=len(active)
        else:sub={g:sp.Integer(1)}
        kk,tt,bb=[p.as_expr().subs(sub) for p in (K,T,B)]
        if kind=='tie':joint.extend(sp.Poly(p.as_expr().subs(sub),*variables) for p in eq)
        elif index==0:joint=[sp.Poly(p.as_expr().subs(g,1),*variables) for p in eq]
        values.append((kk,tt,bb))
        if kind=='interface' and index==0:continue  # canonical affine seam owner
        dd,ff=sp.sympify(d).subs(sub),sp.sympify(f).subs(sub);rho=bb/tt
        weak=((1-S)*(1-rho*dd*dd+rho*dd)/2 if key[1]=='++++' else
              rho*dd*((1-dd)*g if key[1]=='++--' else 1-dd+dd*g).subs(sub))
        squared=[rho,rho*dd*dd];biases=[rho*dd*ff,weak];signs=[1,-1];chambers=['++-+',key[1]]
        if key[0]:squared.reverse();biases.reverse();signs.reverse();chambers.reverse()
        orbits.append({'dimension':0,'physical_chambers':chambers,'strong_feature':1+key[0],
                       'squared_weights':[rational_function(x,variables) for x in squared],
                       'biases':[rational_function(x,variables) for x in biases],
                       'weight_sign_representative':signs,'include_simultaneous_weight_reversal':True,
                       'minimum_loss':rational_function(kk-bb*bb/tt,variables)})
    if kind=='tie':
        k0,t0,b0=values[0];k1,t1,b1=values[1]
        joint.append(sp.Poly((k0-k1)*t0*t1-b0*b0*t1+b1*b1*t0,*variables))
    assert [str(p.as_expr()) for p in joint]==proof['root_equations']
    assert len(orbits)==proof['nonaxis_orbits']
    root={'equations':list(map(encode,joint)),'box':[[str(x-radius),str(x+radius)] for x in center],
          'coordinate':len(center)-1,'selection':'unique simultaneous root certified by exact contraction'}
    return {'status':'verified exact event classification','parameters':{'S':str(S),'I':str(I),'penalty':{'root':'event_root','coordinate':len(center)-1}},
            'event_root':root,'minimum_loss':orbits[0]['minimum_loss'],'axes':[],
            'nonaxis_orbits':len(orbits),'configurations':2*len(orbits),'winning_orbits':orbits,
            'event_kind':kind,'local_transition':proof['local_transition'],'fresh_global_certificate':proof,
            'reconstruction':'Evaluate every rational function at event_root; take positive square roots of squared_weights, apply the sign representative and its simultaneous reversal.'}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);sub=parser.add_subparsers(dest='mode',required=True)
    for mode in ('point','root','event'):
        p=sub.add_parser(mode);p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True)
        if mode!='event':p.add_argument('S');p.add_argument('I');p.add_argument('--backend',choices=('auto','certificate','inverse'),default='auto')
        if mode=='point':p.add_argument('penalty')
        else:p.add_argument('--input',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Fresh report required')
    with stage('unified-MAIS-classification',mode=args.mode):
        if args.mode=='event':result=event(json.loads(args.input.read_text()),args.checkpoint)
        elif args.mode=='point':result=point([args.S,args.I,args.penalty],args.checkpoint,args.backend)
        else:
            specification=json.loads(args.input.read_text());penalty,witness=resolve(specification)
            result=point([args.S,args.I,penalty],args.checkpoint,args.backend)
            result['exact_input_root']={'specification':specification,'verification':witness}
        result.update(schema=1,python=platform.python_version(),z3_version=z3.get_version_string())
        names=('mais_classify.py','exact_root_input.py','mais_exact_v3.py','certified_point_v3.py','certified_event_v2.py',
               'inverse_critical_selector_v2.py','algebraic_fiber_v2.py','exact_real_decision.py')
        result['entry_source_hashes']={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in names}
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED unified',args.mode,'classification;',result['configurations'],'configurations',flush=True)
