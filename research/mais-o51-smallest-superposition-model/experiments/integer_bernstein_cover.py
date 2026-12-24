"""Exact tensor Bernstein sign checks with integer-scaled coefficient arrays."""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm

import numpy as np
import sympy as sp


def coefficients(poly, box, with_scale=False, degrees=None):
    if poly.is_zero:
        result=np.zeros(tuple(n+1 for n in degrees) if degrees is not None else (1,)*len(box),dtype=object)
        return (result,1) if with_scale else result
    den, integral=poly.clear_denoms(convert=True)
    total_scale=int(den)
    dims=tuple(n+1 for n in (poly.degree_list() if degrees is None else degrees))
    values=np.zeros(dims,dtype=object)
    for key,v in integral.terms():
        values[key]=int(v)
    for axis,(left,right) in enumerate(box):
        lo,hi=F(left),F(right)
        if not lo<hi:
            raise ValueError("Invalid box")
        n=dims[axis]-1
        # Bernstein coefficient k of x^i after x=lo+(hi-lo)y.
        rows=[[sum(F(comb(i,j)*comb(k,j),comb(n,j))*lo**(i-j)*(hi-lo)**j
                   for j in range(min(i,k)+1)) for i in range(n+1)] for k in range(n+1)]
        scale=lcm(*(x.denominator for row in rows for x in row))
        total_scale*=scale
        matrix=np.array([[int(x*scale) for x in row] for row in rows],dtype=object)
        values=np.moveaxis(np.tensordot(matrix,values,axes=(1,axis)),0,axis)
    return (values,total_scale) if with_scale else values


def halves(values,axis):
    row=np.moveaxis(values,axis,0)
    n=len(row)-1
    left=np.empty_like(row)
    right=np.empty_like(row)
    for i in range(n+1):
        left[i]=row[0]*2**(n-i)
        right[n-i]=row[-1]*2**(n-i)
        row=row[:-1]+row[1:]
    return np.moveaxis(left,0,axis),np.moveaxis(right,0,axis)


def positive_cover(polys,box,max_depth=52):
    # The disjunction tests strict positivity of at least one polynomial per leaf.
    tables=[coefficients(p,box) for p in polys]
    def visit(tables,region,depth):
        if any(t.min()>0 for t in tables):
            return 1
        if depth==max_depth or all(t.max()<=0 for t in tables):
            raise ValueError(f"Unresolved region {region}")
        # Ignore constant directions and split the worst remaining variation.
        pivot=max(tables,key=lambda t: float(F(int(t.min()),max(1,int(abs(t).max())))))
        axis=max(range(pivot.ndim),key=lambda i:
                 abs(np.diff(pivot,axis=i)).max() if pivot.shape[i]>1 else 0)
        children=[halves(t,axis) for t in tables]
        lo,hi=region[axis]; mid=(lo+hi)/2
        return sum(visit(list(group),region[:axis]+[part]+region[axis+1:],depth+1)
                   for group,part in zip(zip(*children),[(lo,mid),(mid,hi)]))
    return visit(tables,list(box),0)

def packed(table):
    """Outward fixed-point bounds scaled by a common positive factor per table."""
    maximum=max(1,int(abs(table).max()))
    scaled=table*(1<<53)
    return (np.asarray(scaled//maximum,dtype=np.int64),
            np.asarray(-((-scaled)//maximum),dtype=np.int64))


def packed_halves(pair,axis):
    result=[]
    for upper,values in enumerate(pair):
        row=np.moveaxis(values,axis,0)
        left=np.empty_like(row)
        right=np.empty_like(row)
        for i in range(len(left)):
            left[i]=row[0]
            right[-1-i]=row[-1]
            row=(row[1:]+row[:-1]+upper)//2
        result.append((np.moveaxis(left,0,axis),np.moveaxis(right,0,axis)))
    return tuple(zip(*result))
