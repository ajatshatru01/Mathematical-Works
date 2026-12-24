"""Three-variable rational map and exact fold/cusp equations; no exclusion claim."""
import json,sys,hashlib
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
import check_dense_stationary_shape as old
from exact_root_input import encode
from progress_log import stage
q,d,h=sp.symbols('q d h');variables=(q,d,h);w=sp.Symbol('w')

def build():
    pol=lambda expr:sp.Poly(expr,*variables,domain=sp.QQ)
    subst={old.s:1-q,old.d:d,old.f:1-h}
    with stage('compact-affine-coordinates'):
        N,D,A0,B0=[sp.expand(z.subs(subst,simultaneous=True)) for z in (old.N,old.D,old.A,old.B)]
        v=q/3-q*q/4;A=A0+(w-1)*v*(d**4+d*d);B=B0+(w-1)*v*d*d
        U=sp.expand(B*D-N*A);balance=sp.expand(d*(N*sp.diff(A,d)-2*D*sp.diff(B,d))+2*U)
        E=sp.cancel(balance/(d*q*old.factor));E0=E.subs(w,0);C=6*d*(4-3*q)*(D-d*d*N)
        assert sp.cancel(sp.diff(E,w)+C)==0
        importance=sp.cancel(E0/C)
        penalty=sp.cancel(U.subs(w,importance)/(2*N*d*d))
        value=sp.cancel((q/3+w*v-N*B/D).subs(w,importance))
        rho=N/D;strong=q/3-2*rho*(B0-v*d*d)+rho*rho*(A0-v*(d**4+d*d))
        weak=v*((1-rho*d*d)**2+rho*rho*d*d)
        swap=sp.cancel((importance-1)*(weak-strong))
        rational={name:tuple(map(pol,sp.fraction(sp.cancel(expr)))) for name,expr in
                  [('importance',importance),('penalty',penalty),('value',value),('scale',N/D),
                   ('weak_feasibility',q*(D+N*(d-d*d))/2-d*N),('axis_gap_1',value-v),('axis_gap_2',value-importance*v),('swap_gap',swap)]}
        for name,pair in rational.items():print('MAP',name,[(p.total_degree(),len(p.terms())) for p in pair],flush=True)
    with stage('reduced-fold-polynomial'):
        p,c=rational['importance'];u,vv=rational['penalty']
        wd=p.diff(d)*c-p*c.diff(d);wh=p.diff(h)*c-p*c.diff(h)
        ld=u.diff(d)*vv-u*vv.diff(d);lh=u.diff(h)*vv-u*vv.diff(h)
        raw=wd*lh-wh*ld
        # Polynomial factorization preserves ALL zero factors; no chart factor is silently discarded.
        _,factors=sp.factor_list(raw.as_expr(),*variables)
        fold=[(pol(z),m) for z,m in factors]
        print('FOLD_FACTORS',[(p.total_degree(),len(p.terms()),m) for p,m in fold],flush=True)
    return {'status':'exact formula construction only; no exclusion decision','variables':list(map(str,variables)),
            'rational_maps':{k:[encode(p) for p in pair] for k,pair in rational.items()},
            'fold_factors':[{'polynomial':encode(p),'multiplicity':int(m)} for p,m in fold],
            'importance_tangent':[encode(wh),encode(-wd)],
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    if path.exists():raise RuntimeError('Fresh output required')
    path.write_text(json.dumps(build(),indent=2)+'\n')
