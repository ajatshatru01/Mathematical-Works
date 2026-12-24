"""Exact seed where a finite common orbit meets the continuous axis threshold."""
import argparse,json,hashlib,platform,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
from check_unequal_internal_exchange import contraction,interval
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import sp,Q,d,f,g,s,a,b,chamber_moment
from check_central_rays import A0,B0,h

def verify(data=None):
    import verify_local_coefficients as local
    theta=sp.Symbol('theta');gens=(s,theta,h)
    substitute={local.S:s,local.th:theta}
    Cr=local.Cr.subs(substitute);v=local.v.subs(local.S,s);q=1-s
    loc=(v-Cr)/2;debt=2*q/3-v
    M=2*B0*B0/debt-A0
    polynomial=lambda x:sp.Poly(x,*gens)
    equations=[polynomial(sp.fraction(sp.cancel(x))[0]) for x in
               (sp.diff(Cr,theta),4*B0*B0.diff(h)-debt*A0.diff(h),M-loc)]
    if data is None:
        with stage('lower-disappearance-join-proposal'):
            proposal=sp.nsolve([p.as_expr() for p in equations],gens,['.501658','.081','.29'],prec=75,tol=sp.Float('1e-65'),maxsteps=100)
            data={'center':[str(sp.floor(x*10**50)/10**50) for x in proposal],'radius':'1/'+str(10**40)}
    center=list(map(Q,data['center']));radius=Q(data['radius']);at=dict(zip(gens,center))
    ratio=contraction(equations,center,radius)
    displaced=center.copy();displaced[0]+=Q(1,10**6)
    try:contraction(equations,displaced,radius)
    except ValueError:pass
    else:raise AssertionError('Accepted a false crossing root')
    signs={}
    def positive(expr,label):
        nn,dd=sp.fraction(sp.cancel(expr));nb=interval(polynomial(nn),center,radius);db=interval(polynomial(dd),center,radius)
        if nb[0]>0 and db[0]>0:bounds=(nb[0]/db[1],nb[1]/db[0])
        elif nb[1]<0 and db[1]<0:bounds=(nb[1]/db[0],nb[0]/db[1])
        else:raise ValueError('Unproved seed sign '+label)
        signs[label]=list(map(str,bounds))
    for expr,label in ((s-Q(10520508391,20971520000),'S lower'),(Q(21041016799,41943040000)-s,'S upper'),
                       (theta,'theta positive'),(q/2-theta,'theta below q/2'),(h,'h positive'),(1-h,'h below one'),
                       (loc,'positive local threshold'),(debt,'positive scale debt'),(B0,'positive cross moment'),
                       (Cr.diff(theta,2),'positive axis slope Hessian'),
                       (local.cubic.subs({**substitute,local.I:1}),'positive axis cubic'),
                       (M.diff(s)-loc.diff(s),'positive S crossing derivative')):
        positive(expr,label)
    scale=debt/(2*B0)
    positive(v/(4*scale**2)+loc/2-v/2,'positive importance crossing derivative')
    moment=chamber_moment(s,a,-1,b,'++-+')
    positive(moment.diff(a,2).subs({a:1,b:h})-scale*moment.diff(a).subs({a:1,b:h}),'negative common signal derivative')
    with stage('lower-disappearance-join-common-Hessian'):
        K,T,B=[p.as_expr().subs(importance,1) for p in systems()[0,'++-+']]
        variables=(d,f,g);sub={d:1,f:h,g:h,ell:loc}
        H=[[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x,y))*T*T
             +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
             +B*B*T.diff(x,y)*T-2*B*B*T.diff(x)*T.diff(y) for y in variables] for x in variables]
        H=[[polynomial(p.subs(sub,simultaneous=True)) for p in row] for row in H]
        C=sp.Matrix([[p.eval(at) for p in row] for row in H])
        L,_=C.LDLdecomposition(hermitian=False)
        W=L.inv().applyfunc(lambda x:Q(round(float(x)*10**6),10**6));assert W.det()!=0
        limits={}
        for i in range(3):
            for j in range(i,3):
                pp=sum((H[k][l]*W[i,k]*W[j,l] for k in range(3) for l in range(3)),polynomial(0))
                lo,hi=interval(pp,center,radius)
                limits[i,j]=lo if i==j else max(abs(lo),abs(hi))
        assert all(limits[i,i]>0 for i in range(3))
        assert all(4*limits[i,j]**2<limits[i,i]*limits[j,j] for i in range(3) for j in range(i+1,3))
        signs['positive common Hessian']={str(k):str(v) for k,v in limits.items()}
    return {'status':'verified','scope':'lower disappearance crossing seed and local continuation signs',
            'proof_inputs':data,'equations':[str(p.as_expr()) for p in equations],
            'root_contraction_ratio':str(ratio),'signs':signs,'false_root_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--input',type=Path);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report')
    with stage('unequal-lower-disappearance-join'):
        report=verify(json.loads(args.input.read_text())['proof_inputs'] if args.input else None)
        files=[Path(__file__),*[Path(__file__).with_name(name) for name in ('verify_local_coefficients.py',
            'check_unequal_internal_exchange.py','check_unequal_parameter_rectangle.py','check_intermediate_disappearance.py','check_central_rays.py')]]
        report['source_hashes']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        from importlib.metadata import version
        report.update(python=platform.python_version(),versions={'sympy':version('sympy')})
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED lower disappearance join seed',args.report,flush=True)
