"""Fourth variation after completing the unclipped affine square."""
from ordinary_implicit_chart import *
def scalar(S,x,h0,T,sign):
    q=1-S;m=q/2;v=q/3-m*m
    a=S*q/3;b=q*q/12
    z=1/x;c=b*z*(1+T*z);cx=-b*z*z*(1+2*T*z)
    r=-(3*a*h0*h0+4*c*h0**3)/2
    fT=b*z*z*h0**4
    V=v*(1-x/T)-m*r/T-fT/(2*T)
    P=x*(2*v*(T-x)-2*m*r+cx*h0**4)
    X=x*sign
    Z=2-6*a*h0-12*c*h0*h0
    if not Z>0 or not P>0:return None
    hx=-2*m-4*cx*h0**3;ht=2*m-4*b*z*z*h0**3
    cross=-2*v-2*m*m+2*b*z**3*h0**4-hx*ht/Z
    radial=2*(v-V)+2*m*m-ht*ht/Z
    def path(y):
        t=T*y
        u=-(hx*X+ht*t)*(1/Z)
        r1=m*(X-t)-u
        hh=m*(x-T)
        # Taylor coefficients in tau up to order four, x(tau)=x*exp(sign*tau).
        H=[h0,u,hh/2,arb(0),arb(0)]
        def mul(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(5)]
        H2=mul(H,H);H3=mul(H,H2);H4=mul(H2,H2)
        den=[1,1,2,6,24]
        inv=[z*(-sign)**i/den[i] for i in range(5)]
        inv2=[z*z*(-2*sign)**i/den[i] for i in range(5)]
        W=mul([T,t,T/2,arb(0),arb(0)],inv2)
        clip=24*(a*H3[4]+b*sum((inv[i]+W[i])*H4[4-i] for i in range(5)))
        # v terms simplify using scale stationarity. 3(x-T)^2+3T(x-T)=3x(x-T).
        return (8*v*x*(2*x-T-sign*t)+3*T*(2*m*r+fT)+2*m*r*x+8*m*X*r1-clip)*(1/P)
    return (X*cross/P,T*radial/P,path)
def fourth(box):
    S,D,H,K=map(lambda a:coord(*a),box)
    if not D>0:return 'wide'
    q=1-S
    def time(x,u):
        l=q*q*u**3/(3*x*x)
        return divide(q*x+1+S-2*u+S*q*u*u+l*x,q-l)
    t1=time(1/D,H);t2=time(D,D*K)
    if not t1.overlaps(t2):return 'bias'
    T=t1.intersection(t2)
    if not T>0:return 'wide'
    a=scalar(S,1/D,H,T,1);b=scalar(S,D,D*K,T,-1)
    if a is None or b is None:return 'wide'
    if not a[1]+b[1]>0:return 'wide'
    y=-(a[0]+b[0])/(a[1]+b[1])
    variable=flint.arb_poly([0,1])
    return (a[2](variable)+b[2](variable))(y)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('corner'):
        for depth in (16,12,10,8,6):
            print(depth,fourth(((0,depth),(2**depth-1,depth),(0,depth),(0,depth))),flush=True)
    with stage('low-survivors'):
        src=ROOT_OUT/'ordinary-common-low-p2.json'
        paths=[p for p,v in json.loads(src.read_text())['rows'].items() if v=='retain']
        counts=Counter();rows={}
        for j,p in enumerate(paths):
            box=tuple((int(p[i::4],2),len(p[i::4])) for i in (1,0,2,3))
            val=fourth(box)
            why=val if isinstance(val,str) else 'quartic' if val<0 else 'retain'
            rows[p]=[why,str(val)];counts[why]+=1
            if j%50==0:emit('quartic-check',completed=j+1,total=len(paths),counts=dict(counts))
        print(counts,flush=True)
        target=ROOT_OUT/'ordinary-square-p2.json';assert not target.exists()
        target.write_text(json.dumps(rows))
