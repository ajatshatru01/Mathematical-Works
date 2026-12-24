"""Sign-invariant projection/lifting with exact univariate algebraic samples.

A cell is stored by its indexed real roots over the parent, never by a
floating approximation. Nullified polynomials impose no sections on a fiber.
"""
from functools import lru_cache
from itertools import combinations
import sympy as sp
import os
from z3.z3num import Numeral, RealVar, isolate_roots
from z3 import RealVal
from progress_log import stage,emit
from exact_resultant import resultant as exact_resultant
from projection_checkpoint import cached_projection
from exact_determinant import determinant as polynomial_determinant


def rational(value):
    value=sp.Rational(value)
    return Numeral(RealVal(f"{value.p}/{value.q}"))


@lru_cache(maxsize=8192)
def factors(expr):
    if not expr.free_symbols:
        return ()
    with stage('factorization',variables=len(expr.free_symbols)):
        return tuple(p for p, _ in sp.factor_list(expr)[1])


def polynomial_prefixes(expr, variable):
    """Exactly the formal leading degrees that can survive specialization."""
    coeff=sp.Poly(expr,variable).all_coeffs()
    for start,a in enumerate(coeff):
        if a==0:
            continue
        if start<len(coeff)-1:
            yield coeff[start:]
        if not a.free_symbols:
            break


def gcd_pivots(a,b):
    """Principal truncated Sylvester determinants, including the resultant."""
    m,n=len(a)-1,len(b)-1
    if n>m:
        yield from gcd_pivots(b,a)
        return
    if n==0:
        return
    # The resultant fast path also handles fixed-degree coprime polynomials.
    v=sp.Dummy()
    with stage('resultant',left_degree=m,right_degree=n):
        result=exact_resultant(sp.Poly.from_list(a,v).as_expr(),sp.Poly.from_list(b,v).as_expr(),v)
    yield result
    if result!=0 and not result.free_symbols:
        return
    for j in range(1,n):
        size=m+n-2*j
        rows=[]
        for coeff,count in ((a,n-j),(b,m-j)):
            for shift in range(count):
                rows.append(([0]*shift+coeff+[0]*size)[:size])
        with stage('subresultant_determinant',matrix_size=size,index=j):
            backend=os.environ.get('MAIS_DETERMINANT_BACKEND','flint')
            if backend not in ('sympy','flint'):
                raise ValueError('MAIS_DETERMINANT_BACKEND must be sympy or flint')
            determinant=(polynomial_determinant(rows) if backend=='flint' else
                         sp.Matrix(rows).det(method="domain-ge"))
        yield determinant


def project(polys,var):
    return cached_projection(polys,var,_project_uncached)


def _project_uncached(polys,var):
    emit('projection_start',variable=str(var),input_polynomials=len(polys))
    out=set()
    def add(expr):
        out.update(factors(expr))
    active=[]
    for p in polys:
        if not p.has(var):
            add(p)
            continue
        for c in sp.Poly(p,var).all_coeffs():
            add(c)
        prefixes=list(polynomial_prefixes(p,var))
        for a in prefixes:
            n=len(a)-1
            deriv=[(n-i)*v for i,v in enumerate(a[:-1])]
            for coeff in gcd_pivots(a,deriv):
                add(coeff)
        active.append(prefixes)
    pairs=len(active)*(len(active)-1)//2
    for pair_index,(left,right) in enumerate(combinations(active,2),1):
        emit('projection_pair',variable=str(var),pair_index=pair_index,pairs=pairs,
             output_factors_so_far=len(out))
        for a in left:
            for b in right:
                for coeff in gcd_pivots(a,b):
                    add(coeff)
    emit('projection_end',variable=str(var),output_polynomials=len(out))
    return tuple(sorted(out,key=sp.default_sort_key))


def tower(polys,order):
    levels=[tuple(sorted({f for p in polys for f in factors(p)},key=sp.default_sort_key))]
    for var in reversed(order[1:]):
        levels.append(project(levels[-1],var))
    return tuple(reversed(levels))


@lru_cache(maxsize=16384)
def terms(expr,order):
    return tuple(sp.Poly(expr,*order,domain=sp.QQ).terms())


def value(expr,order,sample):
    total=rational(0)
    for powers,coeff in terms(expr,order):
        mon=rational(coeff)
        for x,e in zip(sample,powers):
            if e:
                mon=mon*(x**e)
        total=total+mon
    return total


def roots(expr,order,sample):
    # Evaluate coefficients first. This also detects an identically zero fiber.
    var=order[-1]
    p=sp.Poly(expr,var)
    coeffs=[]
    for coef in p.all_coeffs():
        coeffs.append(value(coef,order[:-1],sample) if sample else rational(coef))
    while coeffs and coeffs[0].is_zero():
        coeffs.pop(0)
    if len(coeffs)<2:
        return []
    # The fixed coefficient parameters precede the single univariate unknown.
    n=len(coeffs)
    x=RealVar(n)
    poly=RealVar(0)
    for i in range(1,n):
        poly=poly*x+RealVar(i)
    with stage('root_isolation',variable=str(var),degree=len(coeffs)-1):
        return isolate_roots(poly,coeffs)


def distinct(values):
    ordered=sorted(values)
    return [x for i,x in enumerate(ordered) if i==0 or not (x==ordered[i-1])]


def cells(polys,order,parent):
    """Return (index, sample, is_section). Sections use odd indices."""
    found=distinct([r for p in polys for r in roots(p,order,parent)])
    one=rational(1)
    if not found:
        return [(0,rational(0),False)]
    result=[(0,found[0]-one,False)]
    for i,r in enumerate(found):
        result.append((2*i+1,r,True))
        if i+1<len(found):
            # Keep rational sectors even between high-degree algebraic sections.
            digits=4
            while True:
                lo=r.upper(digits) if r.is_irrational() else r
                right=found[i+1]
                hi=right.lower(digits) if right.is_irrational() else right
                if lo<hi:
                    break
                digits*=2
            sample=(lo+hi)/rational(2)
        else:
            sample=r+one
        result.append((2*i+2,sample,False))
    return result
