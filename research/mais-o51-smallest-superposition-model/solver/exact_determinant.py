"""Fraction-free Bareiss determinants over exact FLINT polynomial rings."""
import sympy as sp
from flint import fmpq,fmpq_mpoly_ctx

def determinant(rows):
    n=len(rows)
    if any(len(row)!=n for row in rows):
        raise ValueError('Square matrix required')
    if n==0:
        return sp.Integer(1)
    rows=[[sp.sympify(x) for x in row] for row in rows]
    variables=tuple(sorted(set().union(*(x.free_symbols for row in rows for x in row)),key=sp.default_sort_key))
    if not variables:
        return sp.Matrix(rows).det(method='domain-ge')
    context=fmpq_mpoly_ctx.get(tuple(f'x{k}' for k in range(len(variables))),'lex')
    def convert(expr):
        return context.from_dict({tuple(map(int,p)):fmpq(int(c.p),int(c.q))
            for p,c in sp.Poly(expr,*variables,domain=sp.QQ).terms()})
    matrix=[[convert(x) for x in row] for row in rows]
    previous=context.constant(1)
    sign=1
    for k in range(n-1):
        pivot=next((j for j in range(k,n) if matrix[j][k]),None)
        if pivot is None:
            return sp.Integer(0)
        if pivot!=k:
            matrix[k],matrix[pivot]=matrix[pivot],matrix[k]
            sign=-sign
        current=matrix[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                numerator=current*matrix[i][j]-matrix[i][k]*matrix[k][j]
                quotient,remainder=divmod(numerator,previous)
                if remainder:
                    raise ArithmeticError('Nonexact Bareiss division')
                matrix[i][j]=quotient
        for i in range(k+1,n):
            matrix[i][k]=context.constant(0)
        previous=current
    answer=sign*matrix[-1][-1]
    return sp.Poly.from_dict({tuple(map(int,p)):sp.Rational(str(c)) for p,c in answer.to_dict().items()},
                             *variables,domain=sp.QQ).as_expr()
