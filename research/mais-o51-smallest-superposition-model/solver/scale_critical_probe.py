"""Bounded probe of the three-variable, scale-eliminated stationary equations."""
from pathlib import Path
import sys,json,time,subprocess,argparse
ROOT=Path(__file__).resolve().parents[1]

def worker():
    import sympy as sp
    sys.path.insert(0,str(ROOT/'algebraic'))
    from scale_reduction import shape_system,bias_eliminated_system,S,I,lam,SHAPE
    data=shape_system(-1,'++-+','++-+',{S:sp.Rational(1,2),I:1,lam:sp.Rational(1,100)})
    equations=bias_eliminated_system(data)['equations']
    degrees=[sp.Poly(p,*SHAPE).total_degree() for p in equations]
    print(json.dumps({'stage':'equations','degrees':degrees}),flush=True)
    start=time.monotonic()
    basis=sp.groebner(equations,*SHAPE,order='grevlex',method='f5b')
    print(json.dumps({'status':'UNRESOLVED','stage':'basis computed','seconds':time.monotonic()-start,
                      'zero_dimensional':basis.is_zero_dimensional,'basis':[str(p) for p in basis]}),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--worker',action='store_true')
    parser.add_argument('--timeout',type=int,default=60)
    args=parser.parse_args()
    if args.worker: worker()
    else:
        try:
            result=subprocess.run([sys.executable,__file__,'--worker'],text=True,capture_output=True,timeout=args.timeout)
            record={'status':'UNRESOLVED','exit_code':result.returncode,'output':result.stdout,'error':result.stderr}
        except subprocess.TimeoutExpired as err:
            output=err.stdout.decode() if isinstance(err.stdout,bytes) else err.stdout
            record={'status':'UNRESOLVED','stage':'timeout','timeout_seconds':args.timeout,'partial_output':output}
        out=ROOT/'certificates'/'bias-scale-eliminated-probe.json'
        out.write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(record))
