"""A feasible parabolic path through a prospective singular point."""
from ordinary_implicit_chart import *
from interior_bernstein_jets import make
from interior_kernel_cover import block
def fourth(jet,T,y,acc=1):
    F,N,Z,U,J,_=jet
    vel=(J*y-U)/Z
    def diff(p,r,extra=0):
        return sum(comb(r,i)*vel**(r-i)*p[i,r-i+extra] for i in range(r+1))
    direct=diff(F,4)-4*T*y*diff(N,3)
    force=diff(F,2,1)-2*T*y*diff(N,1,1)
    second=diff(N,2)
    h0=acc*T
    return direct+6*(force*acc/2-h0*second)+3*(Z*acc*acc/4-J*acc*acc+T*N[0,0]*acc*acc)
def probe(first,second,acc=1):
    (M,N),(P,Q)=first,second
    if not N[0,1]>0 or not Q[0,1]>0:return 'wide'
    a=M[0,1]/N[0,1];b=P[0,1]/Q[0,1]
    if not a.overlaps(b):return 'bias'
    T=a.intersection(b)
    X=T*N[1,0]-M[1,0];Y=P[1,0]-T*Q[1,0]
    if not X>0 or not Y>0:return 'signal-wide'
    u=block(first,T);v=block(second,T)
    if u is None or v is None:return 'wide'
    A,B,C=[i*Y+j*X for i,j in zip(u[-1],v[-1])]
    if not C>0:return 'radial-wide'
    y=-B/C
    return Y*fourth(u,T,y,acc)+X*fourth(v,T,y,acc)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('build-jets'):
        f=make('strong');g=make('common')
    with stage('corner'):
        for depth in (16,12,10,8,6):
            p='1000'*depth
            print(depth,probe(f(project(p,2)),g(project(p,3))),flush=True)
    with stage('low-survivors'):
        src=ROOT_OUT/'ordinary-common-low-p2.json'
        paths=[p for p,v in json.loads(src.read_text())['rows'].items() if v=='retain']
        counts=Counter()
        for j,p in enumerate(paths):
            v=probe(f(project(p,2)),g(project(p,3)))
            counts[v if isinstance(v,str) else 'quartic' if v<0 else 'retain']+=1
            if j%50==0:emit('quartic-check',completed=j+1,total=len(paths),counts=dict(counts))
        print(counts,flush=True)
