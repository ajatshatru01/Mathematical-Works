"""Exact controls for degree drops, repeated roots and quantified nullification."""
import argparse,json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from exact_event_cells import atom,both,exists,forall,solve
from disappearance_selector import read_value
from threshold_cells import rational
from progress_log import stage


def verify():
    x,y=sp.symbols('control_x control_y',real=True);records=[]
    cases=[('degree_drop',exists((y,),atom(x*y*y+y-1)),lambda n:n>=rational(sp.Rational(-1,4))),
           ('repeated_roots',exists((y,),atom((y*y-x)**2)),lambda n:n>=rational(0)),
           ('nullified_fiber',forall((y,),atom(x*y)),lambda n:n==rational(0)),
           ('strict_discriminant',forall((y,),atom(x*y*y+y-1,'!=')),lambda n:n<rational(sp.Rational(-1,4)))]
    for name,formula,expected in cases:
        with stage('exceptional-CAD-control',case=name):rows=list(solve(formula,free=(x,)))
        assert rows and all(row['truth']==expected(read_value(row['sample'][0])) for row in rows)
        # Every formula has true and false parameter cells; neither constant
        # claim may be accepted merely because a generic sample passed.
        assert {row['truth'] for row in rows}=={False,True}
        records.append({'case':name,'cells':rows,'false_constant_claims_rejected':True})
        print('PASSED',name,'cells',len(rows),flush=True)
    false=[exists((y,),atom(y*y+1)),forall((y,),atom(y*y,'>'))]
    for formula in false:
        rows=list(solve(formula));assert len(rows)==1 and rows[0]['truth'] is False
    return {'status':'verified exact backend controls','scope':'Finite adversarial tests, not a general proof of CAD correctness',
            'records':records,'false_closed_claims_rejected':True,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('projection-exception-controls'):
        report=verify();args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
