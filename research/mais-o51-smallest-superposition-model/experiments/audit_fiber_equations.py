"""Independently derive level and bias equations from physical scalar losses."""
from check_finite_fibers import *
from unified_loss import chamber_loss
from math import prod
k,L,V=sp.symbols('k L V')
v=q/3-q*q/4
def run():
    checks=[]
    for mode in ('++-+','++--','++++'):
        with stage('level-equations',chart=mode):
            affine=mode=='++++'
            x=1/a if affine else a
            y=1/x
            F=chamber_loss(s,x/T,-1/T,(1-h)/T,'++-+')
            if affine:
                bias=q*(1+(1-y)/T)/2
                raw=chamber_loss(s,y/T,-1/T,b,'++++')
                assert sp.cancel(raw.diff(b).subs(b,bias))==0
                G=sp.cancel(raw.subs(b,bias))
                assert sp.cancel(G-v*((1-y/T)**2+1/T**2))==0
            else:G=chamber_loss(s,y/T,-1/T,(1-k)/T,mode)
            J=sp.cancel(T*T*(F+w*G-V)+2*L)
            C=(q/3+w*(v if affine else q/3)-V)
            assert sp.cancel(J.diff(T,2)-2*C)==0
            assert sp.cancel(J.diff(T,2)-C)!=0
            eq=[J.diff(h)]+([] if affine else [J.diff(k)])+[J.diff(T),J-T*J.diff(T)]
            xs=(a,h,T) if affine else (a,h,k,T)
            degrees=[]
            for z in eq:
                n,den=sp.fraction(sp.cancel(z))
                assert len(sp.Poly(den,*xs).terms())==1
                assert not den.free_symbols-{a}
                degrees.append(sp.Poly(n,*xs).total_degree())
            checks.append(dict(chart=mode,degrees=degrees,isolated_complex_bound=prod(degrees)))
            print(mode,degrees,flush=True)
    return dict(charts=checks,configuration_bound=4+4*sum(r['isolated_complex_bound'] for r in checks),
      status='degree and scaling checks only; see analytic finiteness proof',source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    out=ROOT/'certificates/fiber-equation-audit-v1.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2)+'\n')
