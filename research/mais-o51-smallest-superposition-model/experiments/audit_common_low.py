"""Fresh dyadic replay and independent fourth variation using power-series coefficients."""
from audit_interior_radial import *
from flint import arb_poly
from fractions import Fraction
ctx.prec=256
def fraction_box(p):
    ans=[[arb(0),arb(1)] for _ in range(4)]
    for i,c in enumerate(p):
        j=(1,0,2,3)[i%4]
        a,b=ans[j];ans[j][1-int(c)]=(a+b)/2
    return [x.union(y) for x,y in ans]
def terms(S,x,h,T,sign):
    q=1-S;mu=q/2;v=q/3-mu**2
    c=S*q/3;e=q*q/12
    cx=-e*(1+2*T/x)/x**2
    c0=e*(1+T/x)/x
    r=-h**2*(3*c+4*c0*h)/2
    fT=e*h**4/x**2
    sig=x*(2*v*(T-x)-2*mu*r+cx*h**4)
    Z=2-6*c*h-12*c0*h**2
    if not sig>0 or not Z>0:return None
    U=-2*mu-4*cx*h**3;J=2*mu-4*e*h**3/x**2
    xy=sign*x*(-2*(v+mu**2)+2*fT/x-U*J/Z)
    yy=2*v*x+2*mu*r+fT+T*(2*mu**2-J**2/Z)
    y=arb_poly([0,1]);t=y*T
    du=-(U*(sign*x)+t*J)*(1/Z)
    # Monomials in h(tau)^n, multinomial coefficient by counts of linear and quadratic factors.
    from math import factorial as fac
    def power(n,j):
        z=arb_poly([0])
        for k in range(j//2+1):
            l=j-2*k;i=n-k-l
            if i<0:continue
            z+=du**l*(mu*(x-T)/2)**k*h**i*(fac(n)//(fac(i)*fac(k)*fac(l)))
        return z
    def inv(n,j):return arb((-sign*n)**j)/(fac(j)*x**n)
    clip=power(3,4)*c
    for j in range(5):
        a=arb_poly([inv(1,j)+T*inv(2,j)])
        if j>=1:a+=t*inv(2,j-1)
        if j>=2:a+=arb_poly([T*inv(2,j-2)/2])
        clip+=a*power(4,4)*e
    change=8*v*x*(2*x-T-sign*t)+3*T*(2*mu*r+fT)+2*mu*r*x+8*mu*sign*x*(mu*(sign*x-t)-du)-24*clip
    return xy/sig,yy/sig,change*(1/sig)
def check_path(p,depth=0):
    S,d0,h0,k0=fraction_box(p)
    q=1-S
    def time(x,H):
        v=q*q*H**3/(3*x*x)
        assert q-v>0
        return (q*x+1+S-2*H+S*q*H**2+x*v)/(q-v)
    t1=time(1/d0,h0);t2=time(d0,d0*k0)
    if not t1.overlaps(t2):return (1,0)
    T=t1.intersection(t2);assert T>0
    L=terms(S,1/d0,h0,T,1);R=terms(S,d0,d0*k0,T,-1)
    if L and R and L[1]+R[1]>0:
        y=-(L[0]+R[0])/(L[1]+R[1])
        val=(L[2]+R[2])(y)
        if val<0:
            assert not -val<0
            return (0,1)
    assert depth<8,p
    return tuple(x+y for x,y in zip(check_path(p+'0',depth+1),check_path(p+'1',depth+1)))
def audit():
    src=ROOT/'certificates/interior-transverse-regularity-v1.json'
    parent=json.loads(src.read_text())['common']
    inp=ROOT/'experiments/output/common-independent-v1.json'
    data=json.loads(inp.read_text());assert not data['pending']
    assert data['parent']==hashlib.sha256(src.read_bytes()).hexdigest()
    low=lambda p:int(p[1::4] or '0',2)*32<1<<len(p[1::4])
    assert not any(map(low,parent['high']))
    skip={'P','R','penalty','E','swap','gap1','gap2','negative','signal'}
    roots={p for p,r in parent['low'].items() if low(p) and r not in skip}
    assert len(roots)==76
    rows=data['rows']
    def complete(seq):
        allpaths=set(parent['low']).difference(roots).union(parent['high'])
        assert all(len(p)>=20 and p[:20] in roots for p in seq)
        accounting([dict(path=p) for p in seq],list(allpaths))
    complete(rows)
    try:complete(list(rows)[1:])
    except AssertionError:pass
    else:raise AssertionError('lost leaf')
    with stage('reconstruct-inequalities'):
        raw=global_tests(normalized('strong'),normalized('common'))
        ps={k:raw[k] for k in ('E','gap1','gap2','penalty')};ps['penalty']=-ps['penalty']
        deg=tuple(map(max,zip(*(p.degree_list() for p in ps.values()))))
        parentgrid={k:coefficients(p,[(0,1)]*4,degrees=deg) for k,p in ps.items()}
    with stage('integer-witnesses'):
        paths={p for p,r in rows.items() if r[0] in ps}
        prefixes={p[:i] for p in paths for i in range(len(p))}
        stack=[('',parentgrid,[(0,1,1)]*4)];seen=set()
        while stack:
            p,t,e=stack.pop()
            if p in paths:
                name,*rest=rows[p];z=t[name]
                if name=='E':assert positive(z,e) or positive(-z,e)
                else:
                    u=Fraction(rest[0]);b0=z*u.denominator+t['E']*u.numerator
                    assert positive(b0,e) or (name=='penalty' and b0.min()>=0)
                seen.add(p)
                if len(seen)%50==0:emit('gaps',completed=len(seen),total=len(paths))
            elif p in prefixes:
                axis=(1,0,2,3)[len(p)%4];l,r,n=e[axis];pairs={k:halves(v,axis) for k,v in t.items()}
                for j in range(2):
                    ee=e.copy();ee[axis]=(l+r,2*r,n*2) if j else (2*l,l+r,2*n)
                    stack.append((p+str(j),{k:v[j] for k,v in pairs.items()},ee))
        assert seen==paths
    with stage('fourth-replay'):
        work=sorted(set(rows)-seen);a=b=0
        for i,p in enumerate(work):
            assert rows[p][0] in ('quartic','time')
            x,y=check_path(p);a+=x;b+=y
            if i%200==0:emit('fourth',completed=i+1,total=len(work),time=a,negative=b)
        assert b>0
    return dict(status='strict common/common singular winners excluded for 0<S<=1/32',parent=data['parent'],input_hash=hashlib.sha256(inp.read_bytes()).hexdigest(),roots=len(roots),integer=len(seen),bias=a,quartic=b,leaves=len(rows),lost_leaf_and_flipped_sign_rejected=True,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/common-low-ordinary-v1.json';assert not out.exists()
    out.write_text(json.dumps(audit(),indent=2))
