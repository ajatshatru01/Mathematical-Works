"""Independently check an exact feasible stationary axis tie, not global coexistence."""
from pathlib import Path
import argparse
import json
import sys
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
sys.path.insert(0,str(ROOT/'solver'))
from unified_loss import chamber_loss
from exact_certificate_rules import IsolatedRoot, zero_at_root
from rational_interval import rational
from check_axis_family import q


def verify(cert):
    if cert.get('schema') != 'mais-exact-symmetric-tie-v1':
        raise ValueError('Wrong tie schema')
    if (cert['S'],cert['I'],cert['chamber']) != ('3/5','1','++-+'):
        raise ValueError('This replay is scoped to the three-fifths witness')
    r=sp.Symbol('r')
    def poly(coeffs):
        if not isinstance(coeffs,list) or not coeffs:
            raise ValueError('Expected a nonempty exact coefficient list')
        return sp.Poly.from_list([sp.Rational(q(c)) for c in coeffs],r,domain=sp.QQ)
    p=poly(cert['polynomial_coefficients'])
    box=tuple(sp.Rational(q(c)) for c in cert['root_interval'])
    if len(box)!=2:raise ValueError('Wrong root interval')
    root=IsolatedRoot(p,*box);root.checked()
    B=poly(cert['bias_coefficients']).as_expr()
    Lam=poly(cert['lambda_coefficients']).as_expr()
    if box[0]<=0:raise ValueError('Nonpositive squared weights')
    if rational(B,r,box)[0]<=0 or rational(r-B,r,box)[0]<=0:
        raise ValueError('Root not certified inside the ++-+ chamber')
    lam_box=rational(Lam,r,box)
    if lam_box[0]<=0:raise ValueError('Nonpositive regularization')
    S=sp.Rational(3,5)
    axis=(1-S)/3-(1-S)**2/4
    if sp.Rational(q(cert['axis_value']))!=axis:raise ValueError('Wrong axis value')
    t,a,b1,b2,lam=sp.symbols('t a b1 b2 lam')
    full=(chamber_loss(S,a,-t,b1,'++-+')
          +chamber_loss(S,t*t/a,-t,b2,'++-+')+2*lam*t*t)
    subs={t:r,a:r,b1:B,b2:B,lam:Lam}
    # Differentiate before substitution: all four directions are checked.
    obligations=[full-axis]+[sp.diff(full,var) for var in (t,a,b1,b2)]
    for expr in obligations:
        n,d=sp.fraction(sp.cancel(expr.subs(subs)))
        if zero_at_root(root,sp.Poly(d,r,domain=sp.QQ)):
            raise ValueError('Pole in evaluated objective or gradient')
        if not zero_at_root(root,sp.Poly(n,r,domain=sp.QQ)):
            raise ValueError('Exact objective equality or stationarity fails')
    return {'status':'EXACT_STATIONARY_TIE','exact_equality_verified':True,
            'full_stationarity_verified':True,'feasibility_verified':True,
            'global_optimality_verified':False,
            'lambda_interval':[str(v) for v in lam_box],
            'axis_value':str(axis),
            'reason':'Exhaustive exclusion of better competitors remains required'}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    cert=json.loads((ROOT/'certificates/exact-tie-three-fifths.json').read_text())
    result=verify(cert)
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,indent=2))
