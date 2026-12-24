"""Outward rational intervals for the two one-sided cubic tests."""
from singular_global import *
from math import comb
scale=10**42
class I:
    def __init__(self,a,b=None):
        if b is None:b=a
        self.a=Q(sp.floor(a*scale),scale);self.b=Q(sp.ceiling(b*scale),scale)
    def __add__(self,t):
        t=iv(t);return I(self.a+t.a,self.b+t.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,t):return self+-iv(t)
    def __mul__(self,t):
        t=iv(t);p=[x*y for x in (self.a,self.b) for y in (t.a,t.b)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self,t):
        t=iv(t);assert t.a>0
        return self*I(1/t.b,1/t.a)
    def bound(self):return max(abs(self.a),abs(self.b))
def iv(a):return a if isinstance(a,I) else I(a)
def jet(p,at,vec,n):
    res=[I(0) for _ in range(n+1)]
    for e,c in p.terms():
        row=[I(c)]
        for i,count in enumerate(e):
            for _ in range(count):
                row=[a*at[i]+b*vec[i] for a,b in zip(row+[I(0)],[I(0)]+row)][:n+1]
        for j,x in enumerate(row):res[j]=res[j]+x
    return res[n]
def verify(code,r):
    p=gap((0,code));sign=1 if code=='++-+' else -1
    at=[I(x-radius,x+radius) for x in center];at.insert(2,I(int(sign<0)))
    def hess(pt):
        return [jet(p.diff(i).diff(j),pt,[0]*6,0) for i,j in [(d,d),(d,f),(f,f),(d,g),(f,g)]]
    a,b,c,u,v=hess(at);det=a*c-b*b;assert a.a>0 and det.a>0
    vec=[(b*v-c*u)*sign/det,(b*u-a*v)*sign/det,I(sign),I(0),I(0),I(0)]
    box=[x+I(-r,r)*max(1,y.bound()) for x,y in zip(at[:3],vec[:3])]+at[3:]
    a,b,c,_,_=hess(box)
    assert a.a>0 and c.a>0
    m=(a*c-b*b).a/(a+c).b
    assert m>0
    line=[x+I(0,r)*y for x,y in zip(at,vec)]
    cubic=jet(p,line,vec,3)
    C=[jet(p.diff(i),line,vec,2).bound() for i in (d,f)]
    lower=cubic.a-r*sum(z*z for z in C)/(2*m)
    print(code,'slopes',[float(z.a) for z in vec[:2]],'m',float(m),'cubic',float(cubic.a),'adjusted',float(lower),flush=True)
    assert lower>0 and jet(p,at,[-z for z in vec],3).b<0
    return dict(code=code,m=str(m),cubic=str(cubic.a),gradient=list(map(str,C)),lower=str(lower))
if __name__=='__main__':
    with stage('two-sided-local-isolation'):
        r=Q(1,10**int(sys.argv[1]))
        data=[verify(code,r) for code in ('++--','++-+')]
        path=ROOT/f'experiments/output/singular-local-{sys.argv[1]}.json'
        assert not path.exists();path.write_text(json.dumps(data))
