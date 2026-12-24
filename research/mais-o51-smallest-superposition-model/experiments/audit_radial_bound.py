"""Closed lower face S=7/16, open unit coordinates. Rebuild from physical loss."""
from interior_radial_test import *
from replay_affine_exact_cover import accounting
from unified_loss import chamber_loss
from fractions import Fraction as F
def run(tag):
    T=sp.Symbol('T')
    code='++--' if tag=='mixed' else '++-+'
    scaled=sp.cancel(T**2*chamber_loss(s,a/T,-1/T,b/T,code))
    R=sp.diff(scaled,b);N=-R.diff(T);assert R.diff(T,2)==0
    H=sp.cancel(sp.diff(R,b).subs(T,R.subs(T,0)/N))
    expr=sp.cancel(N*((q/3+q*q/4)*H-N*N))
    sub={a:1/d,b:1-h} if tag=='strong' else {a:d,b:1-d*h if tag=='common' else (1-d)*h}
    n,m=sp.fraction(sp.cancel(expr.subs(sub)))
    assert m.subs(d,1)>0 and len(sp.Poly(m,d).terms())==1
    table=coefficients(sp.Poly(n,s,d,h),[(F(7,16),1),(0,1),(0,1)])
    stack=[('',table,[(7,16,16),(0,1,1),(0,1,1)])];rows=[]
    while stack:
        path,t,e=stack.pop()
        if positive(t,e):
            assert not positive(-t,e);rows.append(dict(path=path));continue
        assert len(path)<36 and t.max()>0,(tag,path)
        axis=len(path)%3;lo,hi,den=e[axis]
        for bit,u in enumerate(halves(t,axis)):
            ee=list(e);ee[axis]=(lo+hi,2*hi,2*den) if bit else (2*lo,lo+hi,2*den)
            stack.append((path+str(bit),u,ee))
        if len(rows)>20000:raise RuntimeError('unresolved')
    accounting(rows,[])
    try:accounting(rows[1:],[])
    except AssertionError:pass
    else:raise AssertionError('missing leaf accepted')
    return [x['path'] for x in rows]
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/radial-kernel-bound-v1.json';assert not out.exists()
    data={}
    for tag in ['strong','mixed','common']:
        with stage('independent-scalar-bound',chart=tag):
            data[tag]=run(tag);print(tag,len(data[tag]),flush=True)
    out.write_text(json.dumps(dict(domain='7/16<=S<1, 0<d,h<1',leaves=data,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),false_sign_and_omission_rejected=True),indent=2))
