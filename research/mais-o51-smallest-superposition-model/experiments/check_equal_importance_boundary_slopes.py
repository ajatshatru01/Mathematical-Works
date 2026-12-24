"""Enclose the S derivatives of two global equal-importance phase boundaries."""
import json
from pathlib import Path
import sys
import flint
from flint import arb
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss

def point(value):
    q=sp.Rational(value)
    return arb(int(q.p))/int(q.q)

def evaluate(expr,variables,box):
    def poly(part):
        total=arb(0)
        for powers,coef in sp.Poly(part,*variables,domain=sp.QQ).terms():
            term=point(coef)
            for x,n in zip(box,powers):
                for _ in range(n):term*=x
            total+=term
        return total
    n,d=sp.fraction(sp.cancel(expr))
    denom=poly(d)
    if denom.contains(0):raise ValueError('Denominator may vanish')
    return poly(n)/denom

def horner(coeff,r):
    out=arb(0)
    for c in coeff:out=out*r+point(c)
    return out

def verify():
    flint.ctx.dps=70
    S,r,b,k,h,t=sp.symbols('S r b k h t')
    v=(1-S)/3-(1-S)**2/4
    sym=2*chamber_loss(S,r,-r,b,'++-+')
    a=1+k*t
    asym=chamber_loss(S,a,-t,h*t,'++-+')+v*((1-t*t/a)**2+t*t)
    cross=json.loads((ROOT/'certificates/half-continuum-cross.json').read_text())
    # Parse the full outward bounds from the completed half-slice replay.
    rb,bb,kb,hb,tb=[arb(cross[key]) for key in ('r_II_band','b_II_band','k_I_band','th_I_band','t_I_band')]
    def symmetric_S(s,rr,bb):
        return evaluate(sp.diff(sym,S).subs(S,s),(r,b),(rr,bb))
    s=sp.Rational(1,2)
    ds=symmetric_S(s,rb,bb)-evaluate(sp.diff(asym,S).subs(S,s),(k,h,t),(kb,hb,tb))
    denom=2*(rb**2-tb**2)
    if not denom>0:raise ValueError('Nontransverse branches')
    crossover=-ds/denom
    tie=json.loads((ROOT/'certificates/exact-tie-three-fifths.json').read_text())
    rl,rh=map(point,tie['root_interval'])
    rr=rl.union(rh)
    bias=horner(tie['bias_coefficients'],rr)
    s=sp.Rational(3,5)
    threshold=(point(sp.diff(v,S).subs(S,s))-symmetric_S(s,rr,bias))/(2*rr**2)
    # Envelope derivative of the optimized quadratic at the axis. Evaluate
    # before substituting S-dependent slopes: their first variations vanish.
    scaled=sp.cancel((asym-v)/t**2)
    lead=sp.cancel(scaled.subs(t,0))
    theta=(sp.sqrt(10)-3)/2
    kappa=3*(sp.Rational(1,2)-2*theta)/4
    half={S:sp.Rational(1,2),k:kappa,h:theta}
    hessian=sp.hessian(lead,(k,h)).subs(half)
    if any(sp.simplify(sp.diff(lead,x).subs(half))!=0 for x in (k,h)):
        raise ValueError('Limiting slopes are not stationary')
    if not hessian[0,0]>0 or not sp.simplify(hessian.det())>0:
        raise ValueError('Degenerate limiting slopes')
    u_prime=sp.simplify(-sp.diff(lead,S).subs(half)/2)
    # At the critical slopes the derivative of the stationary lambda map
    # equals -3/4 times the cubic loss coefficient.
    c3=sp.simplify(sp.diff(scaled,t).subs(t,0).subs(half))
    if not c3>0:raise ValueError('Critical branch is not decreasing at t=0')
    separator=sp.Rational(1,10)
    if not 0<u_prime<separator or not crossover>point(separator):
        raise ValueError('Asymmetric phase width derivative is not certified negative')
    print('T_prime(1/2)',crossover,'lambda_c_prime(3/5,1)',threshold)
    if not crossover>0 or not threshold>0:raise ValueError('Slope sign unresolved')
    return {'symmetry_breaking_slope_at_half':str(crossover),'disappearance_slope_at_three_fifths':str(threshold),
            'disappearance_slope_at_half_exact':str(u_prime),'cubic_at_half_exact':str(c3)}

if __name__=='__main__':
    report=verify()
    if '--output' in sys.argv:
        Path(sys.argv[sys.argv.index('--output')+1]).write_text(json.dumps(report,indent=2)+'\n')
