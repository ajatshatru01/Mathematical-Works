"""Versioned, exact local memoization of completed projection layers."""
import hashlib
import json
import os
from pathlib import Path
import uuid
import sympy as sp
from progress_log import emit

def cached_projection(polys,variable,compute):
    directory=os.environ.get('MAIS_PROJECTION_CACHE')
    if not directory:
        return compute(polys,variable)
    variables=tuple(sorted(set().union(*(p.free_symbols for p in polys))|{variable},key=sp.default_sort_key))
    def encode(expressions):
        return [[(list(powers),str(coef)) for powers,coef in sp.Poly(p,*variables,domain=sp.QQ).terms()] for p in expressions]
    here=Path(__file__).resolve().parent
    source_digest=hashlib.sha256(b''.join((here/p).read_bytes() for p in
        ('threshold_cells.py','exact_resultant.py','exact_determinant.py','projection_checkpoint.py'))).hexdigest()
    specification={'schema':1,'sympy':sp.__version__,'source':source_digest,
                   'symbols':list(map(sp.srepr,variables)),'eliminate':variables.index(variable),
                   'polys':encode(polys)}
    key=hashlib.sha256(json.dumps(specification,sort_keys=True).encode()).hexdigest()
    target=Path(directory)/f'{key}.json'
    if target.exists():
        record=json.loads(target.read_text(encoding='utf-8'))
        if record['input_hash']!=key or record['checksum']!=hashlib.sha256(json.dumps(record['output'],sort_keys=True).encode()).hexdigest():
            raise ValueError('Projection checkpoint integrity failure')
        result=[]
        for row in record['output']:
            terms={}
            for powers,coef in row:
                if len(powers)!=len(variables) or powers[variables.index(variable)]!=0 or any(type(p)!=int or p<0 for p in powers):
                    raise ValueError('Invalid projection checkpoint monomial')
                terms[tuple(powers)]=sp.Rational(coef)
            result.append(sp.Poly.from_dict(terms,*variables,domain=sp.QQ).as_expr())
        emit('projection_cache_hit',variable=str(variable),output_polynomials=len(result),key=key)
        return tuple(result)
    result=compute(polys,variable)
    output=encode(result)
    record={'input_hash':key,'output':output,
            'checksum':hashlib.sha256(json.dumps(output,sort_keys=True).encode()).hexdigest()}
    target.parent.mkdir(parents=True,exist_ok=True)
    temporary=target.with_suffix(f'.{uuid.uuid4().hex}.tmp')
    temporary.write_text(json.dumps(record),encoding='utf-8')
    os.replace(temporary,target)
    emit('projection_checkpoint',variable=str(variable),key=key,output_polynomials=len(result))
    return result
