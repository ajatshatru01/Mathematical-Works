"""Unified exact selector with a certified participating sparse frontend."""
import argparse,hashlib,json,sys
from pathlib import Path
import sympy as sp
from mais_classify import point as previous_point,event
from certified_sparse_point import certify as sparse_point
from exact_root_input import resolve
from critical_value_selector import real_input
from progress_log import stage,emit

def point(arguments,checkpoint,backend='auto'):
    parsed=[real_input(x) for x in arguments]
    if backend=='sparse':return sparse_point(*[p for p,_ in parsed])
    if backend=='auto' and all(p is not None for p,_ in parsed):
        s,i,l=[p for p,_ in parsed]
        if 0<s<1 and i>0 and l>0 and 1-s<=sp.Rational(1,2**60) and sp.Rational(4267,10000)<=(min(i,1/i)/(1-s))<=1 and sp.sqrt(1-s).is_Rational:
            try:return sparse_point(s,i,l)
            except ValueError as error:emit('sparse-frontend-unresolved',reason=str(error))
    return previous_point(arguments,checkpoint,backend)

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
    with stage('unified-classification-v2',mode=args.mode):
        if args.mode=='event':result=event(json.loads(args.input.read_text()),args.checkpoint)
        elif args.mode=='point':result=point([args.S,args.I,args.penalty],args.checkpoint,args.backend)
        else:
            spec=json.loads(args.input.read_text());penalty,witness=resolve(spec)
            result=point([args.S,args.I,penalty],args.checkpoint,args.backend)
            result['exact_input_root']={'specification':spec,'verification':witness}
        result['entry_source_hashes']={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in ('mais_classify_v2.py','certified_sparse_point.py','mais_classify.py','exact_root_input.py')}
        args.report.write_text(json.dumps(result,indent=2)+'\n')
        print('VERIFIED unified v2 classification;',result['configurations'],'configurations',flush=True)
