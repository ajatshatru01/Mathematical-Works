"""Prove nonzero constrained cubic for interior singular candidates near the seam."""
from audit_singular_winner import *
from itertools import product
from singular_witness import gap,systems,s
def guard(code):
    p,_=model((0,code));assert p==gap((0,code))
    K,T,B=[z.as_expr() for z in systems()[0,code]]
    full=sp.Poly((K-V)*T-B**2,*A,W,L,V,s)
    assert sp.Poly(full.as_expr().subs(s,S),*A,W,L,V)==p
    p=full
    at=[*center[:2],int(code=='++--'),*center[2:],S]
    def bound(poly,delta):
        # Bernstein on the full closed box, including the seam and extension.
        table,den=coefficients(poly,[(x-delta,x+delta) for x in at],with_scale=True)
        lo,hi=Q(int(table.min()),den),Q(int(table.max()),den)
        return rat((lo+hi)/2)+arb(0,rat((hi-lo)/2))
    import itertools
    for j in (6,7,8,9):
        radius0=Q(1,10**j)
        cache={}
        def derivative(*indices):
            key=tuple(sorted(indices))
            if key not in cache:
                z=p
                for i in key:z=z.diff(A[i])
                cache[key]=bound(z,radius0)
            return cache[key]
        a,b,c,u,v=[derivative(i,k) for i,k in [(0,0),(0,1),(1,1),(0,2),(1,2)]]
        det=a*c-b*b
        if not (a>0 and det>0):continue
        vec=[(b*v-c*u)/det,(b*u-a*v)/det,arb(1)]
        cubic=sum(derivative(i,k,l)*vec[i]*vec[k]*vec[l] for i,k,l in product(range(3),repeat=3))
        sign=1 if code=='++-+' else -1
        if sign*cubic>0:
            assert not -sign*cubic>0
            print(code,radius0,cubic,flush=True)
            assert sign*cubic>rat(Q(1,10**10))
            return dict(code=code,radius=str(radius0),signed_cubic_lower=str((sign*cubic).lower()),transverse_det_lower=str(det.lower()))
    raise AssertionError('no guard found')
if __name__=='__main__':
    out=ROOT/'certificates/singular-interior-guard-v2.json';assert not out.exists()
    rows=[]
    for code in ('++--','++-+'):
        with stage('cubic-exclusion',chart=code):rows.append(guard(code))
    out.write_text(json.dumps(dict(status='verified local strict-interior exclusions only',variables=['d','f','g','I','lambda','loss','S'],center_without_g=list(map(str,center+[S])),rows=rows,sha256=hashlib.sha256(__import__('pathlib').Path(__file__).read_bytes()).hexdigest()),indent=2))
