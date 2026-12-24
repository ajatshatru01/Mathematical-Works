"""Exact strict-interior cusp-equation examples, with physical admissibility checks."""
from probe_interior_cusps import *
from check_unequal_internal_exchange import contraction,interval
from itertools import product
import mpmath as mp
from pathlib import Path
import hashlib
Q=sp.Rational
y,i,j=sp.symbols('y i j')
var=(*X,W,C,y,i,j)
def chart(code,S,seed):
    def term(x,bias,mode):
        m=chamber_moment(S,a,-1,b,mode)
        return sp.cancel((m-T*m.diff(a)).subs({a:x,b:1-bias}))
    F=term(1/d,h,'++-+');G=term(d,k,code)
    J=F+W*G+C*T**2
    P=lambda z:sp.Poly(sp.cancel(z),*var)
    vec=[1,y,i,j]
    D=lambda z:sum(z.diff(x)*v for x,v in zip(X,vec))
    with stage('derive-kernel-equations',chart=code):
        grad=[J.diff(x) for x in X];H=sp.hessian(J,X)
        equations=[P(d**3*z) for z in grad]+[P(d**4*D(z)) for z in grad]+[P(d**5*D(D(D(J))))]
        mp.mp.dps=85
        fun=sp.lambdify(var,[z.as_expr() for z in equations],'mpmath',cse=True)
        D0,H0,K0,T0,W0,loss=seed
        C0=(1+W0)*(1-float(S))/3-loss
        base=[D0,T0,H0,K0,W0,C0];M=np.array(H.subs(dict(zip(var,base)))).astype(float)
        start=[*base,*np.linalg.solve(M[1:,1:],-M[1:,0])]
        sol=mp.findroot(fun,tuple(start),tol=mp.mpf('1e-75'),maxsteps=30)
        # Rescale the unknowns before applying the existing radius-two bound.
        factors=[max(1,int(abs(t))+1) for t in sol]
        pol=[sp.Poly.from_dict({e:c*__import__('math').prod(z**n for z,n in zip(factors,e)) for e,c in p.terms()},var) for p in equations]
        center=[Q(str(x))/z for x,z in zip(sol,factors)];radius=Q(1,10**48)
    with stage('rational-contraction',chart=code):
        ratio=contraction(pol,center,radius)
        bad=center.copy();bad[0]+=Q(1,10**6)
        try:contraction(pol,bad,radius)
        except ValueError:pass
        else:raise AssertionError('false root accepted')
        def bounds(expr):
            p=P(expr)
            z=sp.Poly.from_dict({e:c*__import__('math').prod(t**n for t,n in zip(factors,e)) for e,c in p.terms()},var)
            return interval(z,center,radius)
        def pos(expr):assert bounds(expr)[0]>0
        for z in [d,1-d,h,1-h,k,1-k,T,W,C,d-k if code=='++-+' else k-d]:pos(z)
        q0=1-S;V=(1+W)*q0/3-C;axis=q0/3-q0**2/4
        lam=-d**2*J/2
        if code=='++-+':pos(-lam)
        else:pos(lam);pos(V-axis)
        transverse=H[1:,1:]
        for order in (1,2,3):pos(d**(2*order)*transverse[:order,:order].det())
        # Fourth derivative along the kernel after eliminating transverse variables.
        forcing=sp.Matrix([D(D(z)) for z in grad[1:]])
        quartic=d**12*(D(D(D(D(J))))*transverse.det()-3*(forcing.T*transverse.adjugate()*forcing)[0])
        bound=bounds(quartic)
        assert bound[0]>0 or bound[1]<0
        record=dict(code=code,S=str(S),center=list(map(str,center)),factors=factors,radius=str(radius),ratio=str(float(ratio)),
          scaled_penalty=list(map(str,bounds(lam))),gap_against_axis=list(map(str,bounds(V-axis))),
          fourth_sign=1 if bound[0]>0 else -1,false_root_rejected=True)
        print(code,'scaled penalty',float(bounds(lam)[0]),'gap',float(bounds(V-axis)[0]),'quartic',record['fourth_sign'],flush=True)
        return record
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    out=ROOT/'certificates/interior-cusp-examples-v1.json';assert not out.exists()
    rows=[chart('++-+',Q(7,25),[.730506,.5065067,.243485,1.865389,.9935963,.1066763]),
          chart('++--',Q(4,5),[.4434941,.9481506,.7670892,2.546166,1.0823,.06236019])]
    out.write_text(json.dumps(dict(status='verified two nonglobal examples only',rows=rows,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))
