"""Symbolic fourth-order path audit directly from the common chamber loss."""
from ordinary_common_square import *
from unified_loss import chamber_loss
def check():
    x,H,T,V,L,r,y,u,z=sp.symbols('x H T V L r y u z')
    m=q/2
    A=s*q/3;B=q*q/12
    clip=A*H**3+B*(1/x+T/x**2)*H**4
    exact=sp.cancel(T**2*(chamber_loss(s,x/T,-1/T,(1-H)/T,'++-+')-V))
    R=1-H+m*(x-1-T)
    square=v*((x-T)**2+1)+R**2-V*T**2-clip
    assert sp.cancel(exact-square)==0
    assert sp.cancel(exact.diff(H)+2*R+clip.diff(H))==0
    assert sp.cancel(exact.diff(T)-2*v*(T-x)+2*V*T+2*m*R+clip.diff(T))==0
    assert sp.cancel(exact.diff(x)-2*v*(x-T)-2*m*R+clip.diff(x))==0
    assert sp.cancel(exact.diff(x,H)+2*m+clip.diff(x,H))==0
    assert sp.cancel(exact.diff(T,H)-2*m+clip.diff(T,H))==0
    assert sp.cancel(exact.diff(x,T)+2*v+2*m*m-2*B*H**4/x**3)==0
    assert sp.cancel(exact.diff(T,2)-2*(v-V)-2*m*m)==0
    assert sp.cancel(exact.diff(H,2)-2+clip.diff(H,2))==0
    assert sp.cancel(-exact.diff(H)-(q*(x-T)+1+s-2*H+s*q*H**2+q*q*(x+T)*H**3/(3*x*x)))==0
    for sig in (1,-1):
        with stage('fourth-identity',sign=sig):
            # Chain rule on the actual loss. The log-ratio path is exponential.
            X=x*sig
            t=T*y;acc=m*(x-T)
            def direct(F):
                # Use independent velocity/acceleration symbols while differentiating.
                aa,bb,cc=sp.symbols('aa bb cc')
                cubic=F
                D=lambda w:sig*x*w.diff(x)+aa*w.diff(T)+bb*w.diff(H)
                for _ in range(3):cubic=sp.expand(D(cubic))
                v4=D(cubic)+6*D(D(T0*F.diff(T)+cc*F.diff(H)))+3*(T0**2*F.diff(T,2)+2*T0*cc*F.diff(T,H)+cc**2*F.diff(H,2))
                return v4.subs({aa:t,bb:u,cc:acc,T0:T})
            T0=sp.Dummy('T0')
            raw=direct(exact)
            r1=m*(X-t)-u
            predicted=8*v*x*(2*x-T-sig*t)+3*T*(2*m*R+clip.diff(T))+2*m*R*x+8*m*X*r1-direct(clip)
            # After the scale identity the coefficient of V cancels.
            delta=sp.cancel(raw-predicted-3*T*exact.diff(T))
            assert delta==0,delta
            assert sp.cancel(raw-predicted-3*T*exact.diff(T)+2*direct(clip))!=0
    return dict(square=True,scale=True,bias=True,schur=True,signs=[1,-1],false_clip_sign_rejected=True,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/common-fourth-identities-v1.json';assert not out.exists()
    with stage('physical-check'):out.write_text(json.dumps(check(),indent=2))
