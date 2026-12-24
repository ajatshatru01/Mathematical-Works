from probe_interior_cusps import *
from scipy.optimize import root
def run(tag,starts):
    with stage('build',chart=tag):fn=model(tag)
    rows=[]
    for S0,x0 in starts:
        for step in [.002,-.002]:
            x=np.array(x0)
            for i in range(500):
                S=S0+i*step
                if not 0<S<1:break
                sol=root(lambda u:fn(S,u),x,tol=1e-11)
                if max(abs(sol.fun))>1e-8 or np.linalg.norm(x-sol.x)>.06:break
                x=sol.x;D,H,K=x
                if not (0.01<D<.999999 and 0<H<1 and 0<K<1 and ((K<D)==(tag=='++-+'))):break
                row=fn(S,x,True);rows.append(row)
                if i%20==0:emit('trace',chart=tag,S=S,d=D,penalty=row[6],gap=row[8])
            print(tag,step,i,rows[-1][:9] if rows else None,flush=True)
    good=[r for r in rows if min(r[4:7])>0 and r[8]<=0]
    print('subaxis',len(good),[r[:9] for r in good[::max(1,len(good)//5)]],flush=True)
    return rows
if __name__=='__main__':
    path=ROOT/'experiments/output/trace-interior-cusps-1.json';assert not path.exists()
    path.write_text(json.dumps([run('++-+',[(.28,[.730506,.506507,.243485]),(.04,[.953767,.068165,.022497])]),run('++--',[(.68,[.57456,.890088,.69875])])]))
