"""Cold exact comparison of composite gradients/Hessians with unified moments."""
from pathlib import Path
import sys
import sympy as s
import flint
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'));sys.path.insert(0,str(ROOT/'algebraic'))
flint.ctx.dps=60
import coexistence_replay_kernel as k
from unified_loss import chamber_loss
flint.ctx.dps=60
t,a,b1,b2=s.symbols('t a b1 b2',positive=True)
vs=(t,a,b1,b2)
lam=s.Symbol("lam")
for sign in (-1,1):
    for values in [('4/5','4/5','3/20','3/20'),('1/10','1','1/40','109/400'),
                   ('1/2','3/2','-1/5','-1/10')]:
        vals=list(map(s.Rational,values));ts,aa,bb1,bb2=vals
        xs=list(map(k.point,values))
        code1=k.codes(xs[1],sign*xs[0],xs[2],sign)[0]
        code2=k.codes(xs[0]*xs[0]/xs[1],sign*xs[0],xs[3],sign)[0]
        expr=(chamber_loss(s.Rational(3,5),a,sign*t,b1,code1)
              +chamber_loss(s.Rational(3,5),t*t/a,sign*t,b2,code2)+2*lam*t*t)
        sub=dict(zip(vs,vals))
        v,g,h=k.full(*xs,sign)
        def enclosed(iv,e):
            e=s.Poly(s.cancel(e.subs(sub)),lam);expected=k.arb(0)
            for coefficient in e.all_coeffs():expected=expected*k.regularization()+k.point(str(coefficient))
            assert (iv-expected).contains(0),(iv,e)
        enclosed(v,expr)
        for i in range(4):
            enclosed(g[i],s.diff(expr,vs[i]))
            for j in range(4): enclosed(h[i][j],s.diff(expr,vs[i],vs[j]))
print('PASS: exact independent moment comparisons for value, gradient and Hessian at six points')
assert k.local_box_valid()
print('PASS: interval positive definiteness throughout the fixed local box')
