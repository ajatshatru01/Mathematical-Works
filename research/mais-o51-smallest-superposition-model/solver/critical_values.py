"""Bounded exact Groebner probe for one fixed-parameter stationary system.

This experimental backend reports UNRESOLVED unless subsequent real-root and
global comparisons are certified. A completed basis alone is not a solution.
"""
from pathlib import Path
import argparse
import json
import subprocess
import sys
import time
ROOT=Path(__file__).resolve().parents[1]

def worker():
    import sympy as sp
    sys.path.insert(0,str(ROOT/'experiments'))
    from algebraic_candidates import critical_system,a,t,b1,b2,S,I,lam
    data=critical_system(-1,'++-+','++-+')
    polys=[]
    for eq in data['equations']:
        p=sp.Poly(eq.subs({S:sp.Rational(1,2),I:1,lam:sp.Rational(1,100)}),b1,b2,a,t)
        # Remove only monomial factors in a,t; both are strictly positive.
        terms=p.terms()
        ea=min(powers[2] for powers,coef in terms)
        et=min(powers[3] for powers,coef in terms)
        polys.append(sp.cancel(p.as_expr()/a**ea/t**et))
    started=time.monotonic()
    basis=sp.groebner(polys,b1,b2,a,t,order='grevlex',method='f5b')
    result={'status':'UNRESOLVED','stage':'Groebner basis computed; real-root isolation pending',
            'seconds':time.monotonic()-started,'zero_dimensional':basis.is_zero_dimensional,
            'basis':[str(p) for p in basis], 'parameters':['1/2','1','1/100'],
            'sign':-1,'chambers':['++-+','++-+']}
    print(json.dumps(result))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--worker',action='store_true')
    parser.add_argument('--timeout',type=int,default=60)
    args=parser.parse_args()
    if args.worker:
        worker()
    else:
        started=time.monotonic()
        try:
            p=subprocess.run([sys.executable,__file__,'--worker'],capture_output=True,text=True,timeout=args.timeout)
            if p.returncode==0: result=json.loads(p.stdout)
            else: result={'status':'UNRESOLVED','error':p.stderr}
        except subprocess.TimeoutExpired:
            result={'status':'UNRESOLVED','stage':'Groebner timeout','timeout_seconds':args.timeout}
        result['wall_seconds']=time.monotonic()-started
        out=ROOT/'certificates'/'global-groebner-probe.json'
        out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print(json.dumps({k:v for k,v in result.items() if k!='basis'}))
