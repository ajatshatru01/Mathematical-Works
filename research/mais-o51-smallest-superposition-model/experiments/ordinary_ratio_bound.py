"""Exact bias compatibility on curved ratio regions, including the upper face."""
from audit_interior_radial import *
def run():
    records=[]
    for tag in ('common','mixed'):
        with stage('bias-from-loss',chart=tag):
            first,second=normalized('strong'),normalized(tag)
            def weak(p):return p.as_expr().subs(h,k)
            E=first[2].as_expr()*weak(second[8])-first[8].as_expr()*weak(second[2])
            p=strip(sp.Poly(E,s,d,h,k,domain=sp.ZZ))
            print(tag,sp.factor(p.as_expr().subs({h:1,k:int(tag=='mixed')})),flush=True)
            for idx,row in enumerate((first,second)):
                D,N=row[2].as_expr(),row[8].as_expr()
                derivative=D.diff(h)*N-D*N.diff(h)
                if not (idx==1 and tag=='mixed'):derivative=-derivative
                for poly in (N,derivative):
                    tensor=coefficients(sp.Poly(poly,s,d,h),[(0,1)]*3)
                    assert positive(tensor,[(0,1,1)]*3)
                    assert not positive(-tensor,[(0,1,1)]*3)
        for den in ([2+(1-s)/4,2+(1-s)/3,2+(1-s)/2] if tag=='common' else [1+s]):
            with stage('curved-domain',chart=tag,denominator=str(den)):
                e=sp.cancel(p.as_expr().subs(d,d*(1-s)/den)*den**p.degree(d))
                v0=sp.Poly(e,s,d,h,k)
                a0=coefficients(v0,[(0,1)]*4)
                ok=positive(a0,[(0,1,1),(0,1,2),(0,1,1),(0,1,1)])
                print(tag,den,ok,a0.min(),a0.max(),flush=True)
                if ok:
                    assert not positive(-a0,[(0,1,1)]*4)
                    records.append(dict(chart=tag,denominator=str(den),degree=list(map(int,v0.degree_list())),min=str(a0.min()),max=str(a0.max())))
    assert len({r['chart'] for r in records})==2
    return dict(bounds=records,python=platform.python_version(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/ordinary-ratio-bound-v1.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2))
