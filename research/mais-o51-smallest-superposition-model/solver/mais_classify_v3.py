"""Unified exact selector with a certified participating sparse frontend."""
import argparse,hashlib,json,sys
from pathlib import Path
import sympy as sp
import z3
from numpy.linalg import LinAlgError
from mais_classify import point as previous_point,event
from certified_sparse_point import certify as sparse_point
from exact_root_input import resolve
from critical_value_selector import real_input,number
from progress_log import stage,emit

def point(arguments,checkpoint,backend='auto'):
    if not __debug__:raise RuntimeError('Exact certificate assertions must be enabled')
    parsed=[real_input(x) for x in arguments]
    if any(n is None for _,n in parsed):raise ValueError('Fixed exact parameters required')
    sn,iv,lv=[number(n) for _,n in parsed]
    if not z3.is_true(z3.simplify(z3.And(sn>0,sn<1,iv>0,lv>0))):raise ValueError('Invalid domain')
    if backend not in ('auto','sparse','certificate','inverse'):raise ValueError('Unknown backend')
    if backend=='sparse':return sparse_point(*[p for p,_ in parsed])
    if backend=='auto' and all(p is not None for p,_ in parsed):
        s,i,l=[p for p,_ in parsed]
        if 0<s<1 and i>0 and l>0 and 1-s<=sp.Rational(1,2**60) and sp.Rational(4267,10000)<=(min(i,1/i)/(1-s))<=1 and sp.sqrt(1-s).is_Rational:
            try:return sparse_point(s,i,l)
            except (ValueError,AssertionError,ArithmeticError,TypeError,LinAlgError) as error:
                emit('sparse-frontend-unresolved',reason=str(error),error_type=type(error).__name__)
    if backend=='auto' and all(p is not None for p,_ in parsed):
        try:return previous_point(arguments,checkpoint,'certificate')
        except (ValueError,AssertionError,ArithmeticError,TypeError,LinAlgError) as error:
            emit('point-frontend-unresolved',reason=str(error),error_type=type(error).__name__)
    # Algebraic inputs and failed proposals use the exact value/fiber rule.
    return previous_point(arguments,checkpoint,'inverse' if backend=='auto' else backend)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);sub=parser.add_subparsers(dest='mode',required=True)
    for mode in ('point','root','event'):
        p=sub.add_parser(mode);p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True)
        if mode!='event':
            p.add_argument('S');p.add_argument('I');p.add_argument('--backend',choices=('auto','certificate','inverse','sparse'),default='auto')
        if mode=='point':p.add_argument('penalty')
        else:p.add_argument('--input',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Fresh report required')
    with stage('unified-classification-v3',mode=args.mode):
        if args.mode=='event':result=event(json.loads(args.input.read_text()),args.checkpoint)
        elif args.mode=='point':result=point([args.S,args.I,args.penalty],args.checkpoint,args.backend)
        else:
            spec=json.loads(args.input.read_text());penalty,witness=resolve(spec)
            result=point([args.S,args.I,penalty],args.checkpoint,args.backend)
            result['exact_input_root']={'specification':spec,'verification':witness}
        result['entry_source_hashes']={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in ('mais_classify_v3.py','certified_sparse_point.py','mais_classify.py','exact_root_input.py')}
        args.report.write_text(json.dumps(result,indent=2)+'\n')
        print('VERIFIED unified v2 classification;',result['configurations'],'configurations',flush=True)
