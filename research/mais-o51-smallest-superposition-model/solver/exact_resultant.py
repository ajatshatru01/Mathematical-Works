"""Exact multivariate resultant backend; explicit reference implementation.

Both paths operate over QQ. No floating-point conversion or GPU arithmetic.
"""
import os
import hashlib
import json
from pathlib import Path
import uuid
import sympy as sp
from progress_log import emit

def resultant(left,right,variable,backend=None):
    backend=backend or os.environ.get('MAIS_RESULTANT_BACKEND','flint')
    if backend=='sympy':
        return sp.resultant(left,right,variable)
    if backend!='flint':
        raise ValueError('MAIS_RESULTANT_BACKEND must be flint or sympy')
    from flint import fmpq,fmpq_mpoly_ctx
    variables=(variable,*sorted((left.free_symbols|right.free_symbols)-{variable},key=sp.default_sort_key))
    cache=os.environ.get('MAIS_RESULTANT_CACHE')
    target=None
    if cache:
        inputs={'schema':1,'variables':len(variables),
                'left':[(list(p),str(c)) for p,c in sp.Poly(left,*variables,domain=sp.QQ).terms()],
                'right':[(list(p),str(c)) for p,c in sp.Poly(right,*variables,domain=sp.QQ).terms()]}
        key=hashlib.sha256(json.dumps(inputs,sort_keys=True).encode()).hexdigest()
        target=Path(cache)/f'{key}.json'
        if target.exists():
            saved=json.loads(target.read_text(encoding='utf-8'))
            encoded=json.dumps(saved['terms'],sort_keys=True)
            if saved['input_hash']!=key or hashlib.sha256(encoded.encode()).hexdigest()!=saved['checksum']:
                raise ValueError('Resultant checkpoint integrity failure')
            terms={tuple(p):sp.Rational(c) for p,c in saved['terms']}
            if any(len(p)!=len(variables) or p[0]!=0 or any(type(n)!=int or n<0 for n in p) for p in terms):
                raise ValueError('Invalid resultant checkpoint monomial')
            emit('resultant_cache_hit',key=key)
            return sp.Poly.from_dict(terms,*variables,domain=sp.QQ).as_expr()
    context=fmpq_mpoly_ctx.get(tuple(f'x{k}' for k in range(len(variables))),'lex')
    def convert(expr):
        polynomial=sp.Poly(expr,*variables,domain=sp.QQ)
        return context.from_dict({powers:fmpq(int(coef.p),int(coef.q)) for powers,coef in polynomial.terms()})
    result=convert(left).resultant(convert(right),0)
    terms={tuple(map(int,powers)):sp.Rational(str(coef)) for powers,coef in result.to_dict().items()}
    if target is not None:
        rows=[(list(p),str(c)) for p,c in sorted(terms.items())]
        record={'input_hash':key,'terms':rows,'checksum':hashlib.sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest()}
        target.parent.mkdir(parents=True,exist_ok=True)
        temporary=target.with_suffix(f'.{uuid.uuid4().hex}.tmp')
        temporary.write_text(json.dumps(record),encoding='utf-8')
        os.replace(temporary,target)
        emit('resultant_checkpoint',key=key,terms=len(terms))
    return sp.Poly.from_dict(terms,*variables,domain=sp.QQ).as_expr()
