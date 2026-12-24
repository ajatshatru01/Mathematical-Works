"""Exact denominator-safe importance elimination for affine-weak global winners."""
import json,sys,hashlib
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
import check_dense_stationary_shape as old
from unified_loss import chamber_loss
from progress_log import stage
s,d,f,q,v,N,D=old.s,old.d,old.f,old.q,old.v,old.N,old.D
I=sp.Symbol('relative_importance')

def verify():
    with stage('affine-parameter-elimination-identities'):
        A=old.A+(I-1)*v*(d**4+d*d);B=old.B+(I-1)*v*d*d
        U=B*D-N*A;balance=d*(N*sp.diff(A,d)-2*D*sp.diff(B,d))+2*U
        E=sp.cancel(balance/(d*q*old.factor));E0=sp.cancel(E.subs(I,0));Ec=sp.cancel(sp.diff(E,I))
        assert sp.cancel(E-E0-I*Ec)==0
        assert sp.cancel(Ec+6*d*(3*s+1)*(D-d*d*N))==0
        recovered=E0/(6*d*(3*s+1)*(D-d*d*N))
        assert sp.cancel(E.subs(I,recovered))==0
        c,t,b=sp.symbols('c t b');mu=q/2
        centered=chamber_loss(s,c,-t,b,'++++').subs(b,mu*(1-c+t))
        assert sp.cancel(centered-v*((1-c)**2+t*t))==0
        assert sp.cancel(sp.diff(centered,c)-2*v*(c-1))==0
        assert sp.cancel(Ec+6*d*(3*s+1)*(D+d*d*N))!=0
    files=[Path(__file__),Path(old.__file__),ROOT/'algebraic/unified_loss.py']
    return {'status':'verified symbolic identities with stated global sign dependency',
            'constant_coefficient':str(E0),'importance_coefficient':str(Ec),
            'safe_denominator':'6*d*(3*S+1)*(D-d^2*N)>0 at affine-weak global winners',
            'reason':'rho=N/D, weak signal c=rho*d^2; strict negative weak signal derivative 2*v*(c-1) forces c<1.',
            'dependency':'results/milestone-5-unequal-participation.md and results/algorithmic-coverage-audit.md',
            'scope':'Eliminates importance without losing global affine-weak winners; does not establish absence of singular winners.',
            'false_denominator_identity_rejected':True,
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
if __name__=='__main__':
    p=ROOT/'certificates/affine-importance-elimination-v1.json'
    if p.exists():raise RuntimeError('Fresh output required')
    p.write_text(json.dumps(verify(),indent=2)+'\n');print('VERIFIED affine importance elimination')
