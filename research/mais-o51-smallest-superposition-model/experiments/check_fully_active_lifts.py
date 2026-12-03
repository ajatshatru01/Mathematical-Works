"""All fully-active stationary roots at the Milestone 1 parameters, both signs.

Independent reconstruction of the actual MAIS equations, saturation and RUR.
This closes these two chambers only, not the other seventy systems.
"""
from pathlib import Path
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'));sys.path.insert(0,str(ROOT/'solver'))
from unified_loss import chamber_loss
from algebraic_coverage import check_rur, check_cover


def verify(sign):
    if sign not in (-1,1):raise ValueError('Bad interference sign')
    a,t,b1,b2,u=sp.symbols('a t b1 b2 u')
    variables=(a,t,b1,b2,u);z=sp.Symbol('z')
    def p(e):return sp.Poly(e,*variables,domain=sp.QQ)
    def q(e):return sp.Poly(e,z,domain=sp.QQ)
    loss=(chamber_loss(sp.Rational(1,2),a,sign*t,b1,'++++')
          +chamber_loss(sp.Rational(1,2),t*t/a,sign*t,b2,'++++')+t*t/50)
    equations=[p(sp.fraction(sp.cancel(sp.diff(loss,v)))[0]) for v in (a,t,b1,b2)]
    equations.append(p(u*a*t-1))
    r=sp.Rational(125,262)
    maps=[(q(r),q(1)),(q(z),q(1)),
          (q(sp.Rational(137,1048)-sign*z/4),q(1)),
          (q(sp.Rational(137,1048)-sign*z/4),q(1)),
          (q(sp.Rational(17984728,1953125)*z),q(1))]
    report=check_rur(equations,variables,1,q(z*z-r*r),maps,[1]*6,[(-1,0),(0,1)])
    # Saturation makes a*t nonzero. Positive t selects exactly +r.
    B=sp.Rational(137,1048)-sign*r/4
    corners=(B,r+B,sign*r+B,r+sign*r+B)
    feasible=all(c>=0 for c in corners)
    expected_loss=sp.Rational(685,6288)
    n,d=sp.fraction(sp.cancel(loss))
    # d is a positive rational multiple of a^2 on this chart.
    if sp.cancel(d/a**2)<=0:raise ValueError('Unexpected denominator')
    gap_numerator=p(n-sp.Rational(5,48)*d)
    reduction=sp.groebner([e.as_expr() for e in equations],*variables,domain=sp.QQ).reduce(gap_numerator.as_expr())[1]
    if not reduction.is_Rational or reduction<=0:raise ValueError('Stationary gap not positive')
    tree={'rule':'bound','terms':[{'coefficient':reduction,'square':p(1),'constraints':[]}]}
    check_cover(equations,variables,[],gap_numerator,tree)
    if sp.cancel(loss.subs({a:r,t:r,b1:B,b2:B}))!=expected_loss:raise ValueError('Wrong value')
    report.update(sign=sign,positive_t_roots=1,chamber_feasible=feasible,
                  objective=str(expected_loss),axis_gap='5/1048',
                  chamber_excluded_from_global_minimizers=True)
    return report


if __name__=='__main__':
    import json
    print(json.dumps([verify(-1),verify(1)],indent=2))
