"""Exhaustive exact bias minimization at rational S, alpha and signed z.

This is a one-dimensional certified subsolver, NOT a full network solver.
Unresolved algebraic comparisons raise an exception; never use numeric ties.
"""
from pathlib import Path
import sys
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss

class UnresolvedComparison(RuntimeError):
    pass

def exact_sign(expr):
    expr=sp.cancel(expr)
    if expr==0:
        return 0
    # Exact algebraic-number normalization, followed by real-root sign isolation.
    root=sp.to_number_field(expr).to_root()
    if root==0: return 0
    if root.is_positive is True: return 1
    if root.is_negative is True: return -1
    raise UnresolvedComparison(f'Cannot certify sign of {expr}')

def minimize_bias(S,alpha,z):
    S,alpha,z=map(sp.sympify,(S,alpha,z))
    if any(not x.is_Rational for x in (S,alpha,z)):
        raise ValueError('Current implementation accepts exact rational inputs only.')
    if not (0<S<1 and alpha>0):
        raise ValueError('Require 0<S<1 and alpha>0.')
    q=1-S
    s0=(1-alpha)*q/2 if alpha<=1 else -alpha*(alpha-1)/(alpha+1)
    if z==0:
        value=(1-alpha)**2*(q/3-q**2/4) if alpha<=1 else q*(alpha-1)**2/(3*(alpha+1)**2)
        return dict(status='EXACT_COMPUTATIONAL_CERTIFICATE',biases=[s0],value=value,candidates=1)
    lo,hi=(s0-z,s0) if z>0 else (s0,s0-z)
    cuts=sorted({lo,hi,*[x for x in (sp.S.Zero,-alpha,-z,-alpha-z) if lo<x<hi]})
    b=sp.Symbol('b',real=True)
    candidates=[]
    for left,right in zip(cuts,cuts[1:]):
        mid=(left+right)/2
        code=''.join('+' if v>=0 else '-' for v in (mid,alpha+mid,z+mid,alpha+z+mid))
        f=chamber_loss(S,alpha,z,b,code)
        derivative=sp.Poly(sp.fraction(sp.cancel(sp.diff(f,b)))[0],b)
        if derivative.is_zero:
            raise UnresolvedComparison('Flat bias interval: return a component before claiming completeness.')
        roots=sp.polys.polytools.real_roots(derivative)
        for r in [left,right,*roots]:
            if exact_sign(r-left)>=0 and exact_sign(right-r)>=0:
                if not any(exact_sign(r-old[0])==0 for old in candidates):
                    candidates.append((r,sp.cancel(f.subs(b,r))))
    if not candidates:
        raise UnresolvedComparison('Empty candidate set.')
    winners=[candidates[0]]
    for candidate in candidates[1:]:
        comparison=exact_sign(candidate[1]-winners[0][1])
        if comparison<0: winners=[candidate]
        elif comparison==0: winners.append(candidate)
    return dict(status='EXACT_COMPUTATIONAL_CERTIFICATE',biases=[r for r,v in winners],
                value=winners[0][1],candidates=len(candidates))
