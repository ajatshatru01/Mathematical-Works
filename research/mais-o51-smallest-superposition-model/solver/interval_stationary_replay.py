"""Independent rational-box contraction certificate for a stationary MAIS point.

The original truncated-power loss supplies gradient and Hessian. A rational
inverse of the center Hessian preconditions a Banach fixed-point map. Interval
arithmetic proves self-mapping, contraction, strict chamber inclusion and local
positive definiteness. This proves one local minimum, never global optimality.
"""
from itertools import permutations
from fractions import Fraction
from pathlib import Path
import re
import sys
import sympy as sp
import flint
from flint import arb
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss


def rational_text(value):
    if not isinstance(value,str) or re.fullmatch(r'-?\d+(?:/[1-9]\d*)?',value) is None:
        raise ValueError('Expected an exact rational string')
    return sp.Rational(Fraction(value))


def ball(q):
    q=sp.Rational(q)
    return arb(int(q.p))/arb(int(q.q))


def compiled(expression,variables):
    n,d=sp.fraction(sp.cancel(expression))
    return (sp.Poly(n,*variables,domain=sp.QQ).terms(),sp.Poly(d,*variables,domain=sp.QQ).terms())


def evaluate(compilation,values):
    def polynomial(terms):
        total=arb(0)
        for powers,coefficient in terms:
            term=ball(coefficient)
            for value,power in zip(values,powers):
                if power:term*=value**power
            total+=term
        return total
    numerator,denominator=map(polynomial,compilation)
    if denominator.contains(0):raise ValueError('Interval denominator contains zero')
    return numerator/denominator


def determinant(matrix):
    size=len(matrix);total=arb(0)
    for order in permutations(range(size)):
        inversions=sum(order[i]>order[j] for i in range(size) for j in range(i+1,size))
        term=arb(-1 if inversions%2 else 1)
        for i,j in enumerate(order):term*=matrix[i][j]
        total+=term
    return total


def verify(cert):
    previous=flint.ctx.dps
    flint.ctx.dps=100
    try:return _verify(cert)
    finally:flint.ctx.dps=previous


def _verify(cert):
    if cert.get('schema')!='mais-rational-stationary-box-v1':raise ValueError('Wrong root certificate schema')
    S,I,lam=(rational_text(cert['parameters'][k]) for k in ('S','I','lambda'))
    if not (0<S<1 and I>0 and lam>0):raise ValueError('Inadmissible parameters')
    sign=cert['sign'];codes=cert['chambers']
    if type(sign) is not int or sign not in (-1,1) or len(codes)!=2:
        raise ValueError('Invalid sign/chambers')
    if any(len(c)!=4 or set(c)-set('+-') for c in codes):raise ValueError('Invalid chamber code')
    if len(cert['box'])!=4:raise ValueError('Expected a,t,b1,b2 box')
    box=[tuple(map(rational_text,pair)) for pair in cert['box']]
    if any(len(pair)!=2 or pair[0]>=pair[1] for pair in box):raise ValueError('Invalid rational box')
    if box[0][0]<=0 or box[1][0]<=0:raise ValueError('Positive non-axis chart required')
    values=[ball(lo).union(ball(hi)) for lo,hi in box]
    centers=[(lo+hi)/2 for lo,hi in box];radii=[(hi-lo)/2 for lo,hi in box]
    A,T,B1,B2=values
    for alpha,bias,code in ((A,B1,codes[0]),(T*T/A,B2,codes[1])):
        for value,symbol in zip((bias,alpha+bias,sign*T+bias,alpha+sign*T+bias),code):
            if not (value>0 if symbol=='+' else value<0):
                raise ValueError('Box is not strictly inside its claimed analytic chamber')
    a,t,b1,b2=sp.symbols('a t b1 b2');variables=(a,t,b1,b2)
    loss=(chamber_loss(S,a,sign*t,b1,codes[0])+I*chamber_loss(S,t*t/a,sign*t,b2,codes[1])+2*lam*t*t)
    gradient=[sp.diff(loss,v) for v in variables]
    hessian=sp.hessian(loss,variables)
    center=dict(zip(variables,centers))
    exact_hessian=hessian.subs(center)
    if exact_hessian.det()==0:raise ValueError('Center Hessian is singular')
    inverse=exact_hessian.inv()
    C=[[ball(inverse[i,j]) for j in range(4)] for i in range(4)]
    H=[[evaluate(compiled(hessian[i,j],variables),values) for j in range(4)] for i in range(4)]
    fcenter=[ball(sp.cancel(g.subs(center))) for g in gradient]
    derivative=[[arb(int(i==j))-sum((C[i][k]*H[k][j] for k in range(4)),arb(0))
                 for j in range(4)] for i in range(4)]
    contractions=[sum((abs(e) for e in row),arb(0)) for row in derivative]
    if not all(q<1 for q in contractions):raise ValueError('No certified contraction')
    fixed_center=[ball(centers[i])-sum((C[i][j]*fcenter[j] for j in range(4)),arb(0)) for i in range(4)]
    image=[fixed_center[i]+sum((derivative[i][j]*ball(-radii[j]).union(ball(radii[j]))
                               for j in range(4)),arb(0)) for i in range(4)]
    if not all(image[i]>ball(box[i][0]) and image[i]<ball(box[i][1]) for i in range(4)):
        raise ValueError('Fixed-point map does not map box strictly inside itself')
    minors=[determinant([row[:n] for row in H[:n]]) for n in range(1,5)]
    if not all(m>0 for m in minors):raise ValueError('Positive definiteness not established')
    return {'root_existence_verified':True,'root_uniqueness_in_box_verified':True,
            'strict_local_minimum_verified':True,'global_optimality_verified':False,
            'parameters':cert['parameters'],'chambers':codes,'precision_decimal_digits':100,
            'objective_interval':str(evaluate(compiled(loss,variables),values)),
            'contraction_row_bounds':[str(q) for q in contractions],
            'hessian_leading_minors':[str(m) for m in minors]}
