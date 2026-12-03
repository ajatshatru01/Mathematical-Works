"""Small exact rational interval primitives for certificate checking."""
import sympy as sp

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    vals=[a*b for a in x for b in y]
    return min(vals),max(vals)
def polynomial(expr,var,box):
    out=(sp.S.Zero,sp.S.Zero)
    for coef in sp.Poly(expr,var).all_coeffs():
        out=add(mul(out,box),(coef,coef))
    return out
def rational(expr,var,box):
    n,d=sp.fraction(sp.cancel(expr))
    ni,di=polynomial(n,var,box),polynomial(d,var,box)
    if di[0]<=0<=di[1]: raise ArithmeticError('Denominator interval contains zero')
    return mul(ni,(1/di[1],1/di[0]))
