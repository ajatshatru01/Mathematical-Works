"""Alternative discovery slices with fixed ratio and the symmetric factor scaled out."""
from probe_interior_cusps import *
def run(code):
    fn=model(code);rng=np.random.default_rng(12671);rows=[]
    with stage('ratio-scans',chart=code):
        for d0 in [.05,.12,.20,.28,.36,.45,.55,.6,.65,.7,.75,.8,.85,.9,.94,.97,.99,.995]:
            roots=[]
            def eq(v):
                s0,h0,k0=v
                e,det,cub=fn(s0,(d0,h0,k0))
                return e,det,cub/(1-d0)
            starts=[]
            for j in range(80):
                S=rng.uniform(.01,.99)
                if j<40:
                    H=rng.uniform(.05,1)
                    K=rng.uniform(0,d0) if code=='++-+' else rng.uniform(d0,1)
                else:
                    H=min(.999,1-(1-S)*rng.uniform(.25,1.1))
                    K=min(.999,max(.001,H-(1-d0)*rng.uniform(0,2))) if code=='++-+' else rng.uniform(d0,1)
                starts.append([S,H,K])
            for initial in starts:
                try:
                    sol=root(eq,initial,tol=1e-10,options={'maxfev':140})
                    S,H,K=sol.x
                    if max(abs(sol.fun))>1e-8 or not (.000001<S<.999999 and 0<H<1 and 0<K<1 and (K<d0)==(code=='++-+')):continue
                    if any(np.linalg.norm(sol.x-y)<1e-5 for y in roots):continue
                    row=fn(S,[d0,H,K],True)
                    if min(row[4:6])<=0:continue
                    rows.append(row);roots.append(sol.x)
                    print(code,*[float('%.7g'%x) for x in row[:10]],flush=True)
                except (FloatingPointError,ZeroDivisionError,np.linalg.LinAlgError):pass
            emit('ratio',ratio=d0,roots=len(roots),starts=len(starts))
    return rows
if __name__=='__main__':
    np.seterr(all='raise')
    for code,name in [('++-+','common'),('++--','mixed')]:
        out=ROOT/f'experiments/output/ratio-cusps-{name}-1.json'
        assert not out.exists();out.write_text(json.dumps(run(code)))
