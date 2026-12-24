"""Exact nondegenerate seed where an exchange meets weak activation at I=1.

Numerical coordinates are proposals only; replay uses stored rational inputs.
This certificate supplies local signs, not a global unequal parameter atlas.
"""
import argparse,hashlib,json,platform,sys
from pathlib import Path
from check_low_activation_exchange import E,W,V,N,D,A0,B0,h,seam_gap,interface_field
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import sp,Q,d,f,g,s,a,b,chamber_moment
from check_unequal_internal_exchange import contraction,interval
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
AXES=(d,f,h,s,ell)
def poly(x):return sp.Poly(x,*AXES)

def verify(data=None):
    stat=B0.diff(h)*(2*N*A0+V)-N*B0*A0.diff(h)
    equations=list(map(poly,(E,W,seam_gap(),stat,2*N*ell-V)))
    if data is None:
        with stage('activation-exchange-seed-proposal'):
            proposal=sp.nsolve([p.as_expr() for p in equations],AXES,
                              ['.437','.32','.505','.34412','.01'],prec=75,tol=sp.Float('1e-65'),maxsteps=100)
            data={'center':[str(sp.floor(x*10**50)/10**50) for x in proposal],
                  'radius':'1/'+str(10**40)}
    center=list(map(Q,data['center']));radius=Q(data['radius']);at=dict(zip(AXES,center))
    def bounds(x):return interval(poly(x),center,radius)
    def positive(x,label):
        lo,hi=bounds(x)
        if lo<=0:raise ValueError('Sign not established: '+label)
        signs[label]=[str(lo),str(hi)]
    with stage('activation-exchange-seed-contraction'):
        ratio=contraction(equations,center,radius)
        bad=center.copy();bad[3]+=Q(1,10**6)
        try:contraction(equations,bad,radius)
        except ValueError:pass
        else:raise AssertionError('Accepted displaced false meeting point')
    signs={}
    for x,lo,hi in ((d,Q('.435'),Q('.439')),(f,Q('.318'),Q('.322')),
                    (h,Q('.503'),Q('.508')),(s,Q('.34410'),Q('.34414'))):
        positive(x-lo,str(x)+' lower');positive(hi-x,str(x)+' upper')
    positive(ell,'positive penalty');positive(N,'affine scale numerator');positive(D,'affine scale denominator')
    positive(D/4-N*d*d,'weak squared weight below one quarter')
    K,T,B=[p.as_expr().subs(importance,1) for p in systems()[0,'++-+']]
    high={d:1,f:h,g:h};low={g:1}
    Th,Bh=[p.subs(high,simultaneous=True) for p in (T,B)]
    positive(Th,'high scale denominator');positive(Bh,'high scale numerator')
    positive(Bh*D-Th*N*d,'strict interference ordering')
    # Strict axis gap at the seed; the equal-importance classification
    # supplies exhaustive global comparison, not this sign alone.
    from check_intermediate_disappearance import v
    positive(Bh*Bh-(K-v)*Th,'strict axis gap')
    moment=chamber_moment(s,a,-1,b,'++-+')
    Ma=moment.diff(a).subs({a:1,b:h})
    Maa=moment.diff(a,2).subs({a:1,b:h})
    positive(Th*Maa-Bh*Ma,'negative high-branch signal derivative')
    jac,tangent=interface_field();gap=poly(seam_gap())
    oriented=(poly(tangent(sp.Poly(d,d,f,s)).as_expr())*gap.diff(d)
              +poly(tangent(sp.Poly(f,d,f,s)).as_expr())*gap.diff(f)
              +poly(jac.as_expr())*gap.diff(s))
    positive(jac.as_expr(),'interface Jacobian');positive(oriented.as_expr(),'transverse interface value comparison')
    # Full shape Hessian, with its positive denominator T^3 removed.
    variables=(d,f,g)
    H=[[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x,y))*T*T
        +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
        +B*B*T.diff(x,y)*T-2*B*B*T.diff(x)*T.diff(y)
        for y in variables] for x in variables]
    for name,sub in (('high',high),('interface',low)):
        with stage('activation-exchange-seed-Hessian',branch=name):
            mat=[[poly(p.subs(sub,simultaneous=True)) for p in row] for row in H]
            M=sp.Matrix([[p.eval(at) for p in row] for row in mat])
            L,_=M.LDLdecomposition(hermitian=False)
            C=L.inv().applyfunc(lambda z:Q(round(float(z)*10**6),10**6))
            assert C.det()!=0
            limits={}
            for i in range(3):
                for j in range(i,3):
                    p=sum((mat[k][l]*C[i,k]*C[j,l] for k in range(3) for l in range(3)),poly(0))
                    lo,hi=interval(p,center,radius)
                    limits[i,j]=lo if i==j else max(abs(lo),abs(hi))
            assert all(limits[i,i]>0 for i in range(3))
            assert all(4*limits[i,j]**2<limits[i,i]*limits[j,j] for i in range(3) for j in range(i+1,3))
            signs[name+' Hessian positive definite']={str(k):str(v) for k,v in limits.items()}
    return {'status':'verified','scope':'nondegenerate equal-importance activation/exchange meeting seed; local continuation signs only',
            'proof_inputs':data,'equations':[str(p.as_expr()) for p in equations],
            'signs':signs,'contraction_ratio':str(ratio),'false_root_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report')
    with stage('activation-exchange-seed'):
        result=verify(json.loads(args.input.read_text())['proof_inputs'] if args.input else None)
        files=[Path(__file__),*[Path(__file__).with_name(name) for name in (
            'check_low_activation_exchange.py','check_dense_stationary_shape.py','check_central_rays.py',
            'check_unequal_parameter_rectangle.py','check_intermediate_disappearance.py','check_unequal_internal_exchange.py')]]
        result['source_hashes']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        from importlib.metadata import version
        result.update(python=platform.python_version(),versions={p:version(p) for p in ('sympy','numpy')})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED activation-exchange meeting seed',args.report,flush=True)
