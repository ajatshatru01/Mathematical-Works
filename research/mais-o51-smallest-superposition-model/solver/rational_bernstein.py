"""Exact tensor Bernstein bounds on a closed rational box.

Coefficients are rational. A strictly positive minimum coefficient proves
strict positivity everywhere, including the boundary. No sampling is used.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sympy as sp


def coefficients(poly, box):
    if len(box) != len(poly.gens):
        raise ValueError('Dimension mismatch')
    if any(Q(lo) >= Q(hi) for lo, hi in box):
        raise ValueError('Empty or reversed box')
    variables = sp.symbols('y:'+str(len(box)))
    changed = sp.Poly(poly.as_expr().subs(dict(zip(poly.gens,
        [sp.Rational(lo)+(sp.Rational(hi)-sp.Rational(lo))*y
         for (lo,hi),y in zip(box,variables)])), simultaneous=True), *variables, domain=sp.QQ)
    degrees = tuple(0 if changed.is_zero else max(0, int(changed.degree(v))) for v in variables)
    powers = {i: Q(c) for i,c in changed.terms()}
    result = {}
    for k in product(*(range(n+1) for n in degrees)):
        value = Q(0)
        for i,c in powers.items():
            if all(j <= l for j,l in zip(i,k)):
                for j,l,n in zip(i,k,degrees):
                    c *= Q(comb(l,j),comb(n,j))
                value += c
        result[k] = value
    return degrees,result


def bisect(degrees, values, axis):
    if axis not in range(len(degrees)):
        raise ValueError('Invalid axis')
    others = [j for j in range(len(degrees)) if j != axis]
    left,right = {},{}
    for rest in product(*(range(degrees[j]+1) for j in others)):
        index = [0]*len(degrees)
        for j,k in zip(others,rest): index[j]=k
        row=[]
        for k in range(degrees[axis]+1):
            index[axis]=k;row.append(values[tuple(index)])
        for depth in range(degrees[axis]+1):
            index[axis]=depth;left[tuple(index)]=row[0]
            index[axis]=degrees[axis]-depth;right[tuple(index)]=row[-1]
            row=[(a+b)/2 for a,b in zip(row,row[1:])]
    return left,right


def replay(degrees, values, tree, depth=0):
    if depth > 64:
        raise ValueError('Excessive proof depth')
    if tree == {'positive': True}:
        if not min(values.values()) > 0:
            raise ValueError('Unproved positivity')
        return 1
    if set(tree) != {'axis','left','right'}:
        raise ValueError('Missing or unknown proof branch')
    left,right=bisect(degrees,values,tree['axis'])
    return replay(degrees,left,tree['left'],depth+1)+replay(degrees,right,tree['right'],depth+1)
