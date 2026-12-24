"""Exact feature-loss ordering at the upper equal-importance triple point."""
import json
from pathlib import Path
from check_sparse_exchange import Q,sp,d,f,g,s,den,pieces,local_box,band
from integer_bernstein_cover import coefficients,positive_cover

def verify():
    A,B=next((A,B) for code,A,B in pieces(-1,1,f) if code=='++-+')
    C,E=next((A,B) for code,A,B in pieces(-1,d*d,g) if code=='++--')
    rho=den/(B+E)
    difference=sp.cancel(rho*rho*(C-A)-2*rho*(E-B))
    numerator,denominator=sp.fraction(difference)
    domain=local_box('++--')+[band]
    # Multiply by denominator rather than assume its sign.
    p=sp.Poly(numerator*denominator,d,f,g,s)
    leaves=positive_cover([p],domain)
    midpoint={x:(lo+hi)/2 for x,(lo,hi) in zip((d,f,g,s),domain)}
    assert p.eval(midpoint)>0
    try:
        positive_cover([-p],domain)
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted reversed feature-loss ordering')
    # Envelope derivatives at I=1: choosing feature 1 to be stronger
    # yields V_I=R_weak; its swapped orientation yields V_I=R_strong.
    result={'status':'verified','scope':'asymmetric threshold branch in upper equal-importance coexistence strip',
            'inequality':'R_weak > R_strong','sparsity_interval':list(map(str,band)),
            'box':[[str(a),str(b)] for a,b in domain],
            'positive_cover_leaves':leaves,'reversed_sign_rejected':True,
            'cleared_polynomial':str(p.as_expr()),
            'consequence':'For I=1-epsilon near the triple point, the continuation with feature 1 stronger has strictly smaller loss than its swapped continuation.'}
    print(json.dumps(result,indent=2),flush=True)
    return result

if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Certificate assertions require Python without -O')
    result=verify()
    if '--report' in sys.argv:
        import hashlib,platform
        from importlib.metadata import version
        result.update(python=platform.python_version(),versions={x:version(x) for x in ('sympy','numpy')})
        root=Path(__file__).resolve().parents[1]
        files=[Path(__file__),Path(__file__).with_name('check_sparse_exchange.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('integer_bernstein_cover.py')]
        result['source_hashes']={p.relative_to(root).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        path=root/'certificates'/'unequal-exchange-orientation-v1.json'
        if path.exists():
            raise FileExistsError(path)
        path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
