"""Eliminate the positive common reconstruction scale exactly.

t>0 is the interference amplitude; shape variables are r>0,d1,d2 with
a=t*r,c=t/r,b_i=t*d_i. Both signs and every closed chamber are retained.
"""
from pathlib import Path
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from algebraic_candidates import chamber_F

r,d1,d2,t=sp.symbols('r d1 d2 t',real=True)
S,I,lam=sp.symbols('S I lam',real=True)
SHAPE=(d1,d2,r)

def shape_system(sign,code1,code2,parameters=None):
    J=sp.cancel(chamber_F(S,t*r,sign*t,t*d1,code1)+I*chamber_F(S,t/r,sign*t,t*d2,code2)+2*lam*t**2)
    if parameters: J=sp.cancel(J.subs(parameters))
    poly=sp.Poly(J,t)
    assert poly.degree()<=2
    K=poly.coeff_monomial(1)
    C=-poly.coeff_monomial(t)/2
    B=poly.coeff_monomial(t**2)
    reduced=sp.cancel(K-C**2/B)
    scale=sp.cancel(C/B)
    assert sp.cancel(J.subs(t,scale)-reduced)==0
    # B is strictly positive on feasible shapes since lambda>0. C>0 is
    # necessary for a nonaxis global minimizer; C=0 gives loss at least K>A.
    equations=[]
    for variable in SHAPE:
        eq=sp.fraction(sp.cancel(2*sp.diff(C,variable)*B-C*sp.diff(B,variable)))[0]
        # Remove powers of r only; r>0. Other factors are retained.
        pp=sp.Poly(eq,*SHAPE)
        order=min(powers[2] for powers,coef in pp.terms())
        equations.append(sp.cancel(eq/r**order))
    corners=((d1,r+d1,sign+d1,r+sign+d1),
             (d2,1/r+d2,sign+d2,1/r+sign+d2))
    return dict(K=K,C=C,B=B,scale=scale,reduced=reduced,equations=equations,corners=corners)

def bias_eliminated_system(data):
    C,B=data['C'],data['B']
    C1,B1=sp.diff(C,d1),sp.diff(B,d1)
    scale=sp.cancel(2*C1/B1)
    raw=[C1*sp.diff(B,x)-B1*sp.diff(C,x) for x in (d2,r)]+[2*C1*B-C*B1]
    equations=[]
    for expression in raw:
        eq=sp.fraction(sp.cancel(expression))[0]
        pp=sp.Poly(eq,*SHAPE)
        order=min(powers[2] for powers,coef in pp.terms())
        equations.append(sp.cancel(eq/r**order))
    return dict(scale=scale,equations=equations,required_positive=(C1,B1))
