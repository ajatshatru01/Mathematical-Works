"""Exact transverse cubic-zero seed for the local unequal disappearance join."""
import argparse,hashlib,json,platform,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage

def verify():
    # This dependency replays its coefficient identities, rational quartic
    # sign and exclusion of a spurious resultant branch on import.
    import verify_local_coefficients as c
    sp,S,I,th=c.sp,c.S,c.I,c.th
    boxes=(c.interval,c.theta_box)
    curvature=sp.diff(c.Cr,th,2)
    tangent=sp.cancel(sp.diff(c.cubic,S)*curvature-sp.diff(c.cubic,th)*sp.diff(c.Cr,th,S)).subs(I,1)
    expressions={'positive penalty':(c.v-c.Cr)/2,
                 'positive slope Hessian':curvature,
                 'positive cubic importance derivative':sp.diff(c.cubic,I),
                 'positive cubic sparsity derivative numerator':tangent}
    signs={}
    def positive(expr,label):
        num,den=sp.fraction(sp.cancel(expr))
        nb=c.poly_interval(num,(S,th),boxes);db=c.poly_interval(den,(S,th),boxes)
        if nb[0]>0 and db[0]>0:return [str(nb[0]/db[1]),str(nb[1]/db[0])]
        if nb[1]<0 and db[1]<0:return [str(nb[1]/db[0]),str(nb[0]/db[1])]
        raise ValueError('Unverified positive sign: '+label)
    for label,expr in expressions.items():signs[label]=positive(expr,label)
    quartic=sp.cancel(c.eff.subs({c.k:c.ks,I:1}))
    signs['positive reduced quartic']=positive(quartic,'quartic')
    try:positive(-tangent,'false reverse crossing')
    except ValueError:pass
    else:raise AssertionError('Accepted a false reversed tricritical crossing')
    return {'status':'verified','scope':'local unequal tricritical seed signs; global interpretation uses equal-importance exhaustion',
            'S_polynomial':str(c.poly),'S_interval':list(map(str,c.interval)),
            'theta_interval':list(map(str,c.theta_box)),
            'theta_equation':str(sp.diff(c.Cr,th)),
            'cubic_zero_curve':str(c.Izero),'sign_bounds':signs,'false_crossing_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report')
    with stage('unequal-tricritical-seed'):
        report=verify()
        files=[Path(__file__),Path(__file__).with_name('verify_local_coefficients.py')]
        report['source_hashes']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        from importlib.metadata import version
        report.update(python=platform.python_version(),versions={'sympy':version('sympy')})
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED unequal tricritical seed',args.report,flush=True)
