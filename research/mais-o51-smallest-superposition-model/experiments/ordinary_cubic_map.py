"""Derivative of a cleared Hessian determinant in the lifted null direction."""
from nonaffine_schur import *
from pathlib import Path
import hashlib,os,platform
from math import gcd
folder=ROOT/'experiments/output'
def reduced(tag):
    ctx=flint.fmpz_mpoly_ctx.get(['s','d','h','k'])
    S,x,y,z=ctx.gens()
    def jets(strong):
        mode='++-+' if strong or tag=='common' else '++--'
        m=chamber_moment(s,a,-1,b,mode)
        sub={a:1/d if strong else d,b:1-h if strong else (1-d*k if tag=='common' else (1-d)*k)}
        def poly(q):
            p=sp.Poly(sp.cancel(12*d**2*q.subs(sub)),s,d,h,k,domain=sp.ZZ)
            return ctx.from_dict({e:int(c) for e,c in p.terms()})
        def row(t):
            u=(1 if strong else -1)*a*t.diff(a)
            return [poly(v) for v in (t,t.diff(b),u,t.diff(b,2),u.diff(b))]
        return row(m)+row(m.diff(a))
    with stage('velocity-inputs',chart=tag):
        _,H,X,HH,XH,B,J,Y,JJ,YJ=jets(True)
        _,K,U,KK,UK,D,L,V,LL,VL=jets(False)
        P=K*Y-L*X;R=L*U-K*V
        Z=L*HH-K*JJ;G=L*KK-K*LL
        M=L*XH-K*YJ;N=L*UK-K*VL
        A=R*G*(K*B*Z-(K*J)**2)+P*Z*(K*D*G-(K*L)**2)
        F=R*G*(K*Y*Z-K*J*M)+P*Z*(K*V*G-K*L*N)
        # dx=1, y=dT/T=F/A. Velocities before chart transformation.
        b1,rem=divmod(K*J*F-M*A,Z);assert not rem
        b2,rem=divmod(K*L*F-N*A,G);assert not rem
        mult=x if tag=='common' else 1-x
        vk=x*z*A-b2 if tag=='common' else b2-x*z*A
        vel=[-x*A*mult,-b1*mult,vk]
        assert -vel[1]*Z==mult*(K*J*F-M*A)
        assert G*((x*z*A-vel[2]) if tag=='common' else (vel[2]+x*z*A))==K*L*F-N*A
        orig=folder/f'schur-{tag}-v1.json'
        stored=json.loads(orig.read_text())
        def read(name):return ctx.from_dict({tuple(e):c for e,c in stored[name]})
        det=read('det')
        def strip(v):
            assert v
            v=v//v.content()
            for t in ctx.gens():
                for u in (t,1-t):
                    while True:
                        a0,r=divmod(v,u)
                        if r:break
                        v=a0
            return v
        assert strip(A)==read('radial')
        for t in ctx.gens():
            for u in (t,1-t):
                while True:
                    pairs=[divmod(v,u) for v in vel]
                    if any(r for _,r in pairs):break
                    vel=[v for v,_ in pairs]
        fac=gcd(*(int(v.content()) for v in vel));vel=[v//fac for v in vel]
    with stage('differentiate-fold',chart=tag):
        parts=[]
        for idx,v in enumerate(vel,1):
            parts.append(v*det.derivative(idx))
            emit('contraction',chart=tag,completed=idx,total=3,terms=len(parts[-1]))
        cubic=strip(sum(parts))
        assert strip(sum(parts)-2*parts[0])!=cubic
        print(tag,len(cubic),cubic.degrees(),flush=True)
        def encode(p):return [[list(map(int,e)),int(c)] for e,c in p.terms()]
        return dict(chart=tag,polynomial=encode(cubic),velocity=list(map(encode,vel)),wrong_direction_rejected=True,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),parent=hashlib.sha256(orig.read_bytes()).hexdigest(),flint=flint.__version__,python=platform.python_version())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for tag in ['mixed','common']:
        out=folder/f'ordinary-cubic-{tag}-v1.json';assert not out.exists()
        result=reduced(tag)
        with stage('save-cubic',chart=tag):
            tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(result));os.replace(tmp,out)
