"""Exact normalized Schur equations. x=-log d, y=log t, biases divided by t."""
from check_equal_importance_restricted_crossing import sp,ROOT,s,a,q,v,chamber_moment
from progress_log import emit,stage
import flint,json,sys
d,h,k,b=sp.symbols('d h k b')
def build(tag):
    seam=tag=='seam'
    variables=(s,d,h) if seam else (s,d,h,k)
    ctx=flint.fmpz_mpoly_ctx.get(list(map(str,variables)))
    def poly(p):
        return ctx.from_dict({tuple(e):int(c) for e,c in sp.Poly(p,*variables,domain=sp.ZZ).terms()})
    def moments(strong):
        m=chamber_moment(s,a,-sp.S.One,b,'++-+' if strong or tag=='common' else '++--')
        sig=1/d if strong else d
        bias=1-h if strong else (1-d if seam else (1-d*k if tag=='common' else (1-d)*k))
        def dx(z):return (1 if strong else -1)*a*z.diff(a)
        def deriv(z):
            return [z,dx(z),z.diff(b),dx(dx(z)),dx(z.diff(b)),z.diff(b,2)]
        return [sp.cancel(z.subs({a:sig,b:bias})*12*d**2) for z in deriv(m)+deriv(m.diff(a))]
    with stage('scaled-moment-derivatives',chart=tag):
        p,r=moments(True),moments(False)
        assert all(z.is_polynomial(*variables) for z in p+r)
        A,X,H,XX,XH,HH,B,Y,J,YY,YJ,JJ=map(poly,p)
        C,U,K,UU,UK,KK,D,V,L,VV,VL,LL=map(poly,r)
    # B,D denote twice the cross moments. T=1/t=K/L.
    # X-TY<0 and U-TV>0. W=P/R.
    P=K*Y-L*X;R=L*U-K*V
    E=L*H-K*J
    Z=L*HH-K*JJ;G=L*KK-K*LL
    M=L*XH-K*YJ;N=L*UK-K*VL
    with stage('schur-polynomials',chart=tag):
        def block(B,Y,J,XX,YY,Z,M):
            return K*B*Z-(K*J)**2,K*Y*Z-K*J*M,(L*XX-K*YY)*Z-M**2
        ar,br,cr=block(B,Y,J,XX,YY,Z,M)
        aw,bw,cw=block(D,V,L,UU,VV,G,N)
        # Remove one positive factor ZG from determinant before expansion.
        det=R**2*G*(K*B*(L*XX-K*YY)*Z-K*B*M**2-(K*J)**2*(L*XX-K*YY)-(K*Y)**2*Z+2*K**2*Y*J*M)
        det+=P**2*Z*(K*D*(L*UU-K*VV)*G-K*D*N**2-(K*L)**2*(L*UU-K*VV)-(K*V)**2*G+2*K**2*V*L*N)
        det+=R*P*(ar*cw+aw*cr-2*br*bw)
        scale=poly(12*d**2);base=poly(12*d**2*2*q/3);axis=poly(24*d**2*v)
        value=(P+R)*K*base-L*(R*B+P*D)
        result=dict(E=E,P=P,R=R,penalty=K*(R*B+P*D)-2*L*(R*A+P*C),
                    gap1=value-axis*P*K,gap2=value-axis*R*K,
                    swap=(R-P)*(L*(C-A)-K*(D-B)),det=det,
                    radial=R*G*ar+P*Z*aw,angular=R*G*cr+P*Z*cw)
        assert Z and G and scale
        for name,val in result.items():
            emit('raw-size',quantity=name,terms=len(val),degrees=list(map(int,val.degrees())))
    with stage('positive-factor-removal',chart=tag):
        out={}
        for name,val in result.items():
            assert val
            val=val//val.content()
            for x in ctx.gens():
                for z in (x,1-x):
                    while True:
                        quot,rem=divmod(val,z)
                        if rem:break
                        val=quot
            out[name]=val
            print(name,len(val),val.degrees(),flush=True)
    return out
if __name__=='__main__':
    for tag in sys.argv[1:]:
        path=ROOT/f'experiments/output/schur-{tag}-v1.json'
        assert not path.exists()
        data=build(tag)
        path.write_text(json.dumps({key:[[list(map(int,e)),int(c)] for e,c in z.terms()] for key,z in data.items()}))
