"""Discovery only. Search the singularity and cubic equations in strict interiors."""
from nonaffine_schur import *
import numpy as np
from scipy.optimize import root
from itertools import combinations_with_replacement,permutations
T,W,C=sp.symbols('T W C')
X=(d,T,h,k)
def model(tag):
    def term(x,y,code):
        m=chamber_moment(s,a,-1,b,code)
        return sp.cancel((m-T*m.diff(a)).subs({a:x,b:1-y}))
    F=term(1/d,h,'++-+');G=term(d,k,tag)
    J=F+W*G+C*T**2
    fv=sp.lambdify((s,d,h,k,T),[F,G,F.diff(d),G.diff(d),F.diff(T),G.diff(T),F.diff(h),G.diff(k),G.diff(k,T)],'numpy',cse=True)
    triples=list(combinations_with_replacement(range(4),3))
    hv=sp.lambdify((s,d,h,k,T,W,C),[sp.hessian(J,X),[J.diff(*[X[i] for i in ijk]) for ijk in triples]],'numpy',cse=True)
    mult=np.array([len(set(permutations(t))) for t in triples])
    def check(S,x,detail=False):
        D,H,K=x
        z=fv(S,D,H,K,0.)
        t=-z[-2]/z[-1]
        F0,G0,Fd,Gd,Ft,Gt,e,_,_=fv(S,D,H,K,t)
        w0=-Fd/Gd;c0=-(Ft+w0*Gt)/(2*t)
        l0=-(F0+w0*G0+c0*t*t)/2
        q=1-S;val=(1+w0)*q/3-c0;gap=val-min(1,w0)*(q/3-q*q/4)
        Hs,third=hv(S,D,H,K,t,w0,c0)
        z=np.r_[1.,np.linalg.solve(Hs[1:,1:],-Hs[1:,0])]
        cubic=np.dot(mult*third,np.prod(z[triples],axis=1))
        ans=[e/(1+abs(t)),Hs[0]@z*D**4/q,cubic*D**5/q]
        if detail:return [S,*x,t,w0,l0,val,gap,*np.linalg.eigvalsh(Hs),*ans]
        return ans
    return check
def run(tag):
    with stage('jet-build',chart=tag):fn=model(tag)
    rows=[];rng=np.random.default_rng(7539)
    for S in [.04,.12,.20,.28,.36,.44,.52,.60,.68,.72,.76,.80,.85,.90,.95,.98]:
        found=[]
        for i in range(55):
            D=rng.uniform(.08,.998);H=rng.uniform(.15,1)
            K=rng.uniform(0,D) if tag=='++-+' else rng.uniform(D,1)
            try:
                sol=root(lambda x:fn(S,x),[D,H,K],tol=1e-10,options={'maxfev':120})
                D,H,K=sol.x
                if not (0.001<D<.99999 and 0<H<1 and 0<K<1 and ((K<D)==(tag=='++-+'))):continue
                if max(abs(sol.fun))>1e-8 or any(np.linalg.norm(sol.x-y)<1e-5 for y in found):continue
                row=fn(S,sol.x,True)
                if row[4]<=0 or row[5]<=0:continue
                found.append(sol.x);rows.append(row)
                print(tag,*[float('%.7g'%x) for x in row[:11]],flush=True)
            except (FloatingPointError,ZeroDivisionError,np.linalg.LinAlgError):pass
        emit('slice',chart=tag,S=S,roots=len(found),starts=55)
    return rows
if __name__=='__main__':
    np.seterr(all='raise')
    for tag,name in [('++--','mixed'),('++-+','common')]:
        out=ROOT/f'experiments/output/probe-cusps-{name}-1.json'
        assert not out.exists();out.write_text(json.dumps(run(tag)))
