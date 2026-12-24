"""Sign of the antisymmetric response at the upper symmetric axis tie."""
import json
from pathlib import Path
from check_sparse_exchange import Q,sp,d,f,g,s,den,pieces,local_box,band
from check_intermediate_disappearance import a,b,chamber_moment
from integer_bernstein_cover import positive_cover

def verify():
    h=sp.Symbol('h')
    M=chamber_moment(s,a,-1,b,'++-+')
    Ma=M.diff(a).subs({a:1,b:h})
    Maa=M.diff(a,2).subs({a:1,b:h})
    # Symmetric axis-tie scale: rho=t=(2q/3-v)/(2 B), B=Ma/2.
    slope=sp.cancel(den-Maa)  # t*Ma-Maa = den-Maa
    num,div=sp.fraction(slope)
    p=sp.Poly(-num*div,h,s)
    box=[local_box('++-+')[1],band]
    count=positive_cover([p],box)
    try:
        positive_cover([-p],box)
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted reversed signal-slope sign')
    return {'status':'verified','scope':'symmetric upper equal-importance axis-tie root',
            'inequality':'partial_signal R < 0','polynomial':str(p.as_expr()),
            'box':[[str(lo),str(hi)] for lo,hi in box],
            'leaves':count,'reversed_sign_rejected':True}

if __name__=='__main__':
    import sys,platform,hashlib
    from importlib.metadata import version
    if not __debug__:
        raise RuntimeError('Certificate assertions require Python without -O')
    result=verify()
    print(json.dumps(result,indent=2),flush=True)
    if '--report' in sys.argv:
        root=Path(__file__).resolve().parents[1]
        files=[Path(__file__),Path(__file__).with_name('check_sparse_exchange.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),versions={x:version(x) for x in ('sympy','numpy')},
                      source_hashes={p.relative_to(root).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        path=root/'certificates'/'unequal-common-orientation-v1.json'
        if path.exists():
            raise FileExistsError(path)
        path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
