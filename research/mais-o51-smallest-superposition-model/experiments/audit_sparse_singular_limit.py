"""Exact chamber identities for the uniform sparse singularity exclusion."""
from check_intermediate_disappearance import sp,chamber_moment
from pathlib import Path
import sys,hashlib,platform,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage,emit
q,t,x,b,d,w,r,B=sp.symbols('q t x b d w r B')
def exact(z):
    assert sp.cancel(z)==0
def run():
    rows={}
    with stage('recover-chamber-loss'):
        for code in ['++--','++-+']:
            m=chamber_moment(1-q,x,-t,b,code)
            f=sp.cancel(sp.Rational(1,3)+(m-m.diff(x))/q)
            l=x+b-t
            p=((x+b)**4-b**4)/(12*x*t)
            if code=='++-+':p-=l**4/(12*x*t)
            check=(1-q)*((1-x)**2/3+(x-1)*b+b**2/q+b**3/(3*t))+q*(sp.Rational(1,3)+p-p.diff(x))
            exact(f-check)
            rows[code]=f
            emit('chamber-verified',code=code)
        corner=q*(-l**4/(12*x*t)+l**3/(3*x*t)-l**4/(12*x*x*t))
        exact(rows['++-+']-rows['++--']-corner)
    with stage('compact-ratio-cubic'):
        a=1/(1+d*d);c=1-a
        def coeff(code,z):
            g=sp.cancel(rows[code].subs(b,q*(1-x)/2))
            return sp.cancel(g.diff(q).subs({q:0,x:z,t:d*a}))
        D=lambda z:sp.factor(z.diff(d)/c.diff(d))
        third={}
        for code in rows:
            g=coeff('++-+',a)+coeff(code,c)
            third[code]=D(D(D(g)))
        exact(third['++--']+(1+d**2)**4*(15*d**2+1)/(32*d**3))
        exact(D(third['++-+']).subs(d,1)+38)
        exact(coeff('++-+',1)-(d*a)**2/3+(d*a)**3/6)
    with stage('mixed-axis-expansion'):
        a=1-w*t*t;c=t*t/a
        F=rows['++-+'].subs({x:a,b:0,q:t*r})+w*rows['++--'].subs({x:c,b:t*r*(1-c)/2,q:t*r})
        def E(z):return t*z.diff(t)-r*z.diff(r)
        num,den=sp.fraction(sp.cancel(F))
        assert den.subs(t,0)!=0
        approx=sp.cancel(num/den).series(t,0,5).removeO().expand()
        P2=sp.expand(E(E(approx))-2*E(approx))
        P3=sp.expand(E(P2)-P2)
        lead=w*(1-w)*t**4/3+(w/4-sp.Rational(1,6))*t**4*r-w*t**2*r**3/12-w*t**3*r**2/3
        ref=E(E(lead))-2*E(lead)
        for f,target in [(P2,ref),(P3,E(ref)-ref)]:
            for (i,j,k),v in sp.Poly(f-target,t,r,w).terms():
                if v:assert (k>=1 and i>=3 and j>=3) or (i>=4 and j>=2),(i,j,k,v)
        exact(P2.subs(r,0)-8*w*(1-w)*t**4/3)
        exact(P3.subs(r,0)-8*w*(1-w)*t**4)
        emit('mixed-residual',second=str(sp.factor(P2-ref)),third=str(sp.factor(P3-E(ref)+ref)))
    with stage('common-corner'):
        k=sp.Symbol('k')
        val=corner.diff(t,3).subs({x:t**2,b:t-k*t**2,q:2*t})
        limit=sp.limit(t**2*val,t,0)
        exact(limit+4*k)
        u=t-b
        affine=(sp.Rational(1,3)-q/4)*((1-x)**2+t**2)+(b-q*(1-x+t)/2)**2/q
        exact(rows['++-+']-affine+(1-q)*u**3/(3*t)+q*(1+x)*u**4/(12*x*x*t))
        emit('corner-corrected',limit=str(limit))
    with stage('negative-controls'):
        for fake in [limit+4,third['++--']-(1+d**2)**4*(15*d**2+1)/(32*d**3),D(third['++-+']).subs(d,1)+37,P2.subs(r,0)+8*w*(1-w)*t**4/3]:
            try:exact(fake)
            except AssertionError:continue
            raise AssertionError('accepted false formula')
    return dict(mixed_third=str(third['++--']),common_third=str(third['++-+']),common_fourth_at_one=-38,corner_limit=str(limit),lead=str(lead),negative_controls=4,python=platform.python_version(),sympy=sp.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/sparse-singular-limit-v1.json'
    assert not out.exists()
    report=run();out.write_text(json.dumps(report,indent=2));print(json.dumps(report))
