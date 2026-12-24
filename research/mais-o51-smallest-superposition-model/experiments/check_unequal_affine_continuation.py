"""Exact affine-weak stationary continuation on the activation example ray.

This proves branch uniqueness, monotonicity and axis approach in a stated
ratio window. It does not exclude other global chambers above the interface.
"""
import json,sys,hashlib,platform
from pathlib import Path
import check_dense_stationary_shape as old
from check_symmetric_threshold_band import cover
sp,Q,d,f,s,q,v=old.sp,old.Q,old.d,old.f,old.s,old.q,old.v
S,I=Q(3,10),Q(99999,100000)
N,D=old.N,old.D
A=old.A+(I-1)*v*(d**4+d*d)
B=old.B+(I-1)*v*d*d
U=B*D-N*A
balance=d*(N*A.diff(d)-2*D*B.diff(d))+2*U
E=sp.cancel(balance/(d*q*old.factor))
V=sp.cancel((U-q*d*E/72)/d**2)
W=q*(D+N*(d-d*d))/2-d*N
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage

def verify():
    poly=lambda z:sp.Poly(z.subs(s,S),d,f)
    e,n,den,x,w=map(poly,(E,N,D,V,W))
    domain=[(Q(0),Q(11,20)),(Q(0),Q(1))]
    counts={}
    def check(label,tests,box=domain):
        counts[label]=cover(tests,box)
        print(label,counts[label],flush=True)
    check('positive scale numerator',[n]);check('positive scale denominator',[den])
    check('left bias sign',[-poly(E.subs(f,0))]);check('right bias sign',[poly(E.subs(f,1))])
    check('simple increasing bias root',[e,-e,e.diff(f)])
    tangent=lambda p:e.diff(f)*p.diff(d)-e.diff(d)*p.diff(f)
    decreasing=x*tangent(n)-n*tangent(x)
    check('strictly decreasing penalty',[e,-e,decreasing])
    increasing=den*(n*e.diff(f)+sp.Poly(d,d,f)*tangent(n))-sp.Poly(d,d,f)*n*tangent(den)
    check('strictly increasing interference',[e,-e,increasing])
    check('unique oriented interface',[e,-e,w,-w,-tangent(w)])
    check('affine feasible at small ratio',[poly(E.subs(d,0)),-poly(E.subs(d,0)),poly(W.subs(d,0))])
    check('affine infeasible at large ratio',[poly(E.subs(d,Q(11,20))),-poly(E.subs(d,Q(11,20))),-poly(W.subs(d,Q(11,20)))])
    # Reverse the actual root orientation near a known interface root.
    at={d:Q('0.48146258935897184'),f:Q('0.38164916770363726')}
    small=[(at[z]-Q(1,10**8),at[z]+Q(1,10**8)) for z in (d,f)]
    try:cover([-e.diff(f)],small)
    except ValueError:pass
    else:raise AssertionError('Accepted reversed bias-root derivative')
    # Verify the polynomial identities used to divide out the axis factors.
    assert sp.cancel(balance-d*q*old.factor*E)==0
    assert sp.cancel(U-q*d*E/72-d*d*V)==0
    assert sp.cancel((N/D).subs(d,0)-1)==0
    return {'status':'verified','scope':'unique affine-weak stationary branch on 0<=d<=11/20; not global exhaustion',
            'S':str(S),'I':str(I),'equation':str(e.as_expr()),
            'penalty_numerator':str(x.as_expr()),'penalty_denominator':str((2*n).as_expr()),
            'scale_numerator':str(n.as_expr()),'scale_denominator':str(den.as_expr()),
            'weak_feasibility':str(w.as_expr()),'domain':[[str(a),str(b)] for a,b in domain],
            'check_leaves':counts,'false_derivative_rejected':True,
            'axis_limit_rule':'unique 0<f<1 root E(0,f)=0; lambda_loc=V(0,f)/(2*N(0,f))'}

if __name__=='__main__':
    import argparse
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report path')
    with stage('unequal-affine-continuation'):
        result=verify()
        files=[Path(__file__),Path(old.__file__),Path(__file__).with_name('check_central_rays.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),Path(__file__).with_name('check_symmetric_threshold_band.py'),
               Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Certified affine-weak continuation',args.report,flush=True)
