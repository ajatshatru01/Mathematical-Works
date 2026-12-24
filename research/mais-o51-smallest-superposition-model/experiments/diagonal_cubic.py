"""Remove the antisymmetric zero by integration from d=1, k=h."""
from paired_cubic import *
class Dual:
    def __init__(self,v,x=0,k=0):self.v,self.x,self.k=map(arb,(v,x,k))
    def __add__(self,b):return Dual(self.v+b.v,self.x+b.x,self.k+b.k)
    def __neg__(self):return Dual(-self.v,-self.x,-self.k)
    def __sub__(self,b):return self+(-b)
    def __mul__(self,b):return Dual(self.v*b.v,self.x*b.v+self.v*b.x,self.k*b.v+self.v*b.k)
    def __truediv__(self,b):
        t=divide(self.v,b.v)
        return Dual(t,(self.x-t*b.x)/b.v,(self.k-t*b.k)/b.v)

def gradients(tag):
    groups=families(tag)
    strong=tag=='strong'
    @lru_cache(maxsize=32)
    def scaled(depth,j):
        ps=groups[j];deg=max(p.total_degree() for p in ps)
        return [ring.from_dict({e:int(c)<<((deg-sum(e))*depth) for e,c in p.terms()}) for p in ps]
    @lru_cache(maxsize=4000)
    def get(depth,centers,width,j):
        sub0=[xyz[0]+centers[0],xyz[1]+centers[1],xyz[2]*width+centers[2]]
        den,*nums=[p.compose(*sub0) for p in scaled(depth,j)]
        b=den[zero];db=span(den)
        if not db>0:raise Wide
        steps={1:arb(1<<depth),2:arb(1<<depth)/width}
        def calc(p):
            a=p[zero];g=[b*p[key]-a*den[key] for key in keys]
            rem=p*b**2-den*(a*b+sum(x*y for x,y in zip(xyz,g)))
            err=span(rem)/db
            er={i:(span(rem.derivative(i))-err*span(den.derivative(i)))/db for i in (1,2)}
            def second(i,l):
                v=span(rem.derivative(i).derivative(l))-err*span(den.derivative(i).derivative(l))
                return (v-er[i]*span(den.derivative(l))-er[l]*span(den.derivative(i)))*steps[i]*steps[l]/(db*b**2)
            def first(i):return (arb(g[i])+er[i])*steps[i]/b**2
            val=Dual((arb(a*b)+sum(abs(t) for t in g)*unit+err)/b**2,first(1),0 if strong else first(2))
            if j!=2:return val
            return (val,*(Dual(first(i),second(i,1),0 if strong else second(i,2)) for i in (1,2)))
        return list(map(calc,nums))
    return get

def diagonal(fs,p):
    (s0,n),(d0,m),(h0,l),(k0,r)=box(p)
    assert n==m==l==r and d0+1==2**n
    lo=min(h0,k0);hi=max(h0,k0)+1
    def pair(j):
        return (fs[0](n+1,(2*s0+1,2*d0+1,2*h0+1),1,j),
                fs[1](n+1,(2*s0+1,2*d0+1,lo+hi),hi-lo,j))
    D=Dual(coord(d0,n),1);K=Dual(arb((lo+hi,-n-1),(hi-lo,-n-1)),0,1)
    (t,),(w,)=pair(0);e=t-w
    (x,*_),(z,*_)=pair(1)
    left,right=pair(2)
    B,C=[l[0]*z+r[0]*x for l,r in zip(left[1:],right[1:])]
    y=-B/C
    (u,j),(v0,j0)=pair(3)
    dh=u-j*y;dk=K+(v0-j0*y)/D
    def change(t,vel):return vel*t[2]-D*t[1]
    a,b,c=[change(l,dh)*z+change(r,dk)*x for l,r in zip(left,right)]
    F=a+y*(b+b+y*c)
    return -F.x+F.k*divide(e.x,e.k)
def run():
    src=ROOT_OUT/'paired-full910.json';todo=json.loads(src.read_text())['pending']
    out=ROOT_OUT/f'diagonal-{sys.argv[1]}.json';assert not out.exists()
    with stage('diagonal-jets'):fs=[gradients(t) for t in ('strong','common')]
    rows={};pending=[]
    with stage('diagonal-divided-difference',total=len(todo)):
        for i,p in enumerate(todo,1):
            try:f=diagonal(fs,p)
            except Wide:f=arb(0)
            if f.contains(0):pending.append(p)
            else:rows[p]=1 if f>0 else -1
            if i%25==0 or i==len(todo):
                emit('diagonal-progress',completed=i,total=len(todo),open=len(pending),counts=dict(Counter(rows.values())))
                tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,pending=pending,done=i,parent=hashlib.sha256(src.read_bytes()).hexdigest(),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
                os.replace(tmp,out)
        print(len(rows),len(pending))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
