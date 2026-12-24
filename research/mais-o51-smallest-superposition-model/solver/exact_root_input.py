"""Exact polynomial-box input, including singular but isolated roots.

Sparse coefficient records are data, not strings evaluated as Python code.
Uniqueness is decided exactly; a positive-dimensional or ambiguous input is
rejected rather than mistaken for an exact parameter.
"""
import sympy as sp
import z3
from algebraic_fiber_v2 import geometry
from critical_value_selector import polynomial
from disappearance_selector import read_value,algebraic_text


def encode(poly):
    return {'variables':list(map(str,poly.gens)),
            'terms':[[list(powers),str(coefficient)] for powers,coefficient in poly.terms()]}


def decode(record):
    names=record['variables']
    if not names or len(set(names))!=len(names) or not all(isinstance(x,str) and x for x in names):raise ValueError('Invalid root variables')
    variables=tuple(sp.Symbol(x) for x in names);terms={}
    for powers,coefficient in record['terms']:
        if len(powers)!=len(variables) or any(type(x)!=int or x<0 for x in powers):raise ValueError('Invalid monomial')
        key=tuple(powers)
        if key in terms:raise ValueError('Duplicate monomial')
        terms[key]=sp.Rational(coefficient)
    return sp.Poly.from_dict(terms,*variables,domain=sp.QQ)


def resolve(specification):
    equations=list(map(decode,specification['equations']))
    if not equations or any(p.gens!=equations[0].gens for p in equations):raise ValueError('Inconsistent root variable orders')
    variables=equations[0].gens;zs=tuple(z3.Real('input_root_'+str(j)) for j in range(len(variables)))
    box=specification['box'];coordinate=specification['coordinate']
    if len(box)!=len(variables) or type(coordinate)!=int or not 0<=coordinate<len(variables):raise ValueError('Invalid root box or coordinate')
    constraints=[polynomial(p,dict(zip(variables,zs)))==0 for p in equations]
    for z,pair in zip(zs,box):
        if len(pair)!=2:raise ValueError('Invalid interval')
        lo,hi=map(sp.Rational,pair)
        if lo>hi:raise ValueError('Reversed interval')
        constraints += [z>=z3.RealVal(str(lo)),z<=z3.RealVal(str(hi))]
    result=geometry(constraints,list(zs),enumeration_limit=1)
    if result['dimension']!=0 or result['count']!=1:raise ValueError('Parameter input must select exactly one tuple')
    values=result['points'][0]
    return algebraic_text(read_value(values[coordinate])),{'selected_tuple':values,'geometry':result}
