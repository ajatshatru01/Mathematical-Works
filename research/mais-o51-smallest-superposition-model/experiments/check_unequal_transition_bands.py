"""Quantify the penalty neighborhoods of the two exact transition witnesses."""
import argparse,json,hashlib,platform,sys
from pathlib import Path
from check_intermediate_disappearance import sp,Q,d,f,g,s,v,unit
from check_unequal_parameter_rectangle import systems,importance,ell
from integer_bernstein_cover import coefficients
from check_symmetric_threshold_band import cover
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g)

def bounds(p,box):
    arr,scale=coefficients(p,box,with_scale=True)
    return Q(int(arr.min()),scale),Q(int(arr.max()),scale)

def uniform_root(eqs,variables,parameter,center,box,band):
    gens=(*variables,parameter)
    pp=lambda x:sp.Poly(x,*gens)
    eqs=[pp(p.as_expr()) for p in eqs]
    at={**dict(zip(variables,center)),parameter:sum(band)/2}
    W=sp.Matrix([[p.diff(x).eval(at) for x in variables] for p in eqs]).inv()
    E=[sum((eqs[j]*W[i,j] for j in range(len(eqs))),pp(0)) for i in range(len(eqs))]
    radii=[min(c-lo,hi-c) for c,(lo,hi) in zip(center,box)]
    assert all(r>0 for r in radii)
    # Use a centered cube/rectangle contained in the original certificate box.
    inner=[(c-r,c+r) for c,r in zip(center,radii)]
    absolute=lambda p,dom:max(map(abs,bounds(p,dom)))
    ratios=[];row_norms=[]
    for i,p in enumerate(E):
        fixed=sp.Poly(p.as_expr().subs(dict(zip(variables,center))),parameter)
        offset=absolute(fixed,[band])
        errors=[absolute(pp(int(i==j))-p.diff(x),inner+[band]) for j,x in enumerate(variables)]
        test=(offset+sum(r*a for r,a in zip(radii,errors)))/radii[i]
        if test>=1:
            raise ValueError(f'Uniform contraction row {i} fails')
        ratios.append(test);row_norms.append(sum(errors))
    # Also bound x'=-(W DE)^(-1) W E_lambda in the ordinary maximum norm.
    b=[bounds(-p.diff(parameter),inner+[band]) for p in E]
    kappa=max(row_norms)
    derivative=None
    if kappa<1:
        magnitude=max(max(abs(a),abs(b0)) for a,b0 in b)/(1-kappa)
        derivative=[(lo-row*magnitude,hi+row*magnitude) for (lo,hi),row in zip(b,row_norms)]
    return max(ratios),derivative,inner

def controls():
    x,l=sp.symbols('x l')
    eq=[sp.Poly(x-l,x,l)]
    uniform_root(eq,(x,),l,[Q(0)],[(Q(-1,10),Q(1,10))],(Q(-1,20),Q(1,20)))
    try:
        uniform_root(eq,(x,),l,[Q(0)],[(Q(-1,10),Q(1,10))],(Q(-1),Q(1)))
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted root containment on a false parameter band')
    print('Uniform contraction false-band control passed',flush=True)

def verify(path):
    path=path.resolve()
    record=json.loads(path.read_text(encoding='utf-8'));data=record['proof_inputs']
    assert record['status']=='verified'
    for name,digest in record['source_hashes'].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
    S,I=Q(data['S']),Q(data['I']);center=list(map(Q,data['center']));band=tuple(map(Q,data['penalty_band']))
    activation='box' in data
    branches=[('++-+',VARS,'common'),('++++',VARS[:2],'affine')] if activation else [('++-+',VARS,'common'),('++--',VARS,'mixed')]
    results={}
    for code,variables,name in branches:
        with stage('uniform-transition-branch',kind='activation' if activation else 'exchange',branch=name):
            gens=(*variables,ell);pp=lambda x:sp.Poly(x,*gens)
            K,T,B=[pp(p.as_expr().subs({s:S,importance:I})) for p in systems()[0,code]]
            eq=[2*B.diff(x)*T-B*T.diff(x) for x in variables]
            if activation:
                point=[*center[:2],Q(1)][:len(variables)]
                box=[tuple(map(Q,p)) for p in data['box'][:len(variables)]]
            else:
                offset=0 if name=='common' else 3
                point=center[offset:offset+3]
                box=[tuple(map(Q,p)) for p in data['boxes'][name]]
            ratio,derivative,inner=uniform_root(eq,variables,ell,point,box,band)
            cover([B*B-(K-I*v.subs(s,S))*T],inner+[band])
            if activation and name=='common':
                assert derivative is not None and derivative[2][0]>0
            if not activation:
                low,high=(Q(580,1000),Q(582,1000)) if name=='common' else (Q(571,1000),Q(573,1000))
                cover([pp(d)*B-low*T],inner+[band]);cover([high*T-pp(d)*B],inner+[band])
            results[name]={'contraction_ratio':str(ratio),'derivative_intervals':[[str(a),str(b)] for a,b in derivative] if derivative else None,
                           'root_box':[[str(a),str(b)] for a,b in inner]}
            print('Uniform branch passed',name,flush=True)
    return {'status':'verified','scope':'entire stated penalty band around one certified transition; not a full positive ray',
            'kind':'activation' if activation else 'exchange','S':str(S),'I':str(I),'penalty_band':list(map(str,band)),
            'transition_certificate':path.relative_to(ROOT).as_posix(),'transition_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'branches':results,'false_band_rejected':True}

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,required=True);p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report path')
    with stage('uniform-transition-band'):
        controls();result=verify(args.input)
        result.update(python=platform.python_version(),checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Certified entire transition band',args.report,flush=True)
