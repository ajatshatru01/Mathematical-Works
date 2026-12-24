"""Explicit small-q interval from the four shape variables, without a projection run."""
from audit_interior_radial import normalized,sp,s,d,h,q,ROOT,stage,emit
from pathlib import Path
import json,hashlib,platform
def size(f):
    return [int(f.total_degree()),sum(abs(int(c)) for c in f.coeffs())]
def run():
    shapes={}
    with stage('scalar-polynomial-sizes'):
        for tag in ['strong','common','mixed']:
            M,_,_,_,_,_,B,*_=normalized(tag)
            # Invert the bias substitutions before differentiating at fixed normalized bias.
            z=sp.Symbol('z')
            b={'strong':1-z,'common':(1-z)/d,'mixed':z/(1-d)}[tag]
            polys=[sp.Poly(sp.cancel(p.as_expr().subs({s:1-sp.Symbol('Q'),h:b})),sp.Symbol('Q'),d,z,domain=sp.ZZ) for p in [M,B]]
            sizes=[size(p) for p in polys]
            assert all(deg<=12 and norm<=2**16 for deg,norm in sizes)
            shapes[tag]=sizes
            emit('scalar-bounds',chart=tag,sizes=sizes)
    # Each pair is (total degree bound, log2 l1 height bound).
    def mul(*xs):return tuple(sum(row) for row in zip(*xs))
    def add(n,*xs):return max(x[0] for x in xs),max(x[1] for x in xs)+(n-1).bit_length()
    p=(12,16);D=(2,4);N=X=(12,20)
    U=V=add(2,mul(N,(12,21)),mul(X,(12,21)))
    R=add(2,mul(p,U),mul(p,V))
    Z=add(2,mul(X,R),mul((0,1),N,R))
    # Cleared polynomial in dummy shape and time coordinates before evaluation.
    terms=[mul(D,R,N,N),mul((0,1),D,X,N,p,V),mul((0,1),D,X,N,p,U),
           mul((0,1),D,X,N,p,V),mul((0,1),D,X,N,p,U),mul(D,X,Z)]
    # First term D_dummy R N^2 T^2, second and third -2 D X N T p V etc.
    G=add(6,*terms)
    # Evaluate differentiated jets after T=X/N, with an extra N^2 for all terms.
    jet=mul(G,N,N,(0,16))
    det=add(6,mul(jet,jet,jet))
    n=add(3,det,mul((0,1),jet,jet,jet))
    cubic=add(64,mul(jet,n,n,n))
    b=add(16,mul(jet,n,n))
    quartic=add(2,mul(det,add(256,mul(jet,n,n,n,n))),mul((0,2),add(9,mul(b,b,jet,jet,(0,1)))))
    with stage('projection-height-recurrence'):
        deg,bits=map(max,zip(quartic,cubic,mul(jet,n),det,(256,512)))
        bounds=[[deg,bits]]
        for i in range(3):
            m=4*deg
            deg,bits=m*2*deg,m*(2*bits+(2*deg).bit_length()+m.bit_length())
            bounds.append([deg,bits]);emit('height',completed=i+1,total=3,degree=deg,bits=bits)
    return dict(scalars=shapes,jet=jet,kernel=n,cubic=cubic,quartic=quartic,bounds=bounds,exponent=bits+1,python=platform.python_version(),sympy=sp.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/sparse-limit-height-v1.json';assert not out.exists()
    report=run();out.write_text(json.dumps(report,indent=2));print(json.dumps(report))
