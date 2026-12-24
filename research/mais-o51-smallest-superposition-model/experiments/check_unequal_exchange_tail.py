"""Join the explicit internal exchange to disappearance without an open gap."""
import argparse,json,hashlib,sys,platform
from pathlib import Path
from check_unequal_internal_exchange import verify as exclude,poly
from check_unequal_transition_bands import uniform_root
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import sp,Q,d,f,g,s
from check_symmetric_threshold_band import cover
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
VARS=(d,f,g)

def read_certificate(name):
    path=ROOT/'certificates'/name;record=json.loads(path.read_text())
    assert record['status']=='verified'
    for file,digest in record.get('source_hashes',{}).items():
        assert hashlib.sha256((ROOT/file).read_bytes()).hexdigest()==digest
    return record,hashlib.sha256(path.read_bytes()).hexdigest()

def prepare(tie,threshold):
    from copy import deepcopy
    data=deepcopy(tie['proof_inputs'])
    lo=Q(data['penalty_band'][0]);hi=Q(threshold['proof_inputs']['penalty_band'][1])
    data['penalty_band']=list(map(str,(lo,hi)))
    S,I=Q(data['S']),Q(data['I']);center=list(map(Q,data['center']))
    for code,label,offset in [('++-+','common',0),('++--','mixed',3)]:
        _,T,B=[poly(p.as_expr().subs({s:S,importance:I})) for p in systems()[0,code]]
        equations=[(2*B.diff(x)*T-B*T.diff(x)).as_expr() for x in VARS]
        roots=[]
        for lv in (lo,(lo+hi)/2,hi):
            hint=sp.nsolve([p.subs(ell,lv) for p in equations],VARS,center[offset:offset+3],prec=60,tol=sp.Float('1e-50'),maxsteps=100)
            roots.append([sp.floor(x*10**25)/10**25 for x in hint])
        padding=[Q(1,10**7)]*3 if label=='common' else [Q(1,10**5),Q(1,10**6),Q(1,10**5)]
        data['boxes'][label]=[[str(min(r[j] for r in roots)-padding[j]),str(max(r[j] for r in roots)+padding[j])] for j in range(3)]
    (dl,dh),(fl,fh),(gl,gh)=[tuple(map(Q,p)) for p in data['boxes']['common']]
    data['boxes']['swapped-common']=[list(map(str,p)) for p in [(1/dh,1/dl),(1-dh+dl*gl,1-dl+dh*gh),(1-dh+dl*fl,1-dl+dh*fh)]]
    return data

def verify(data,tie,threshold,checkpoint):
    global_files=['check_unequal_internal_exchange.py','check_unequal_parameter_rectangle.py',
                  'check_intermediate_disappearance.py','check_symmetric_threshold_band.py','integer_bernstein_cover.py']
    hashes={name:hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest() for name in global_files}
    if checkpoint.exists():
        cached=json.loads(checkpoint.read_text())
        assert cached['source_hashes']==hashes and cached['proof_inputs']==data
        result=cached['result']
        print('Reused verified global exclusion and curvature checkpoint',flush=True)
    else:
        result=exclude(data)  # Recheck global exclusions on the entire NEW band.
        checkpoint.write_text(json.dumps({'status':'verified','scope':'global exclusions and local curvature only; uniform continuation still required',
                                          'source_hashes':hashes,'proof_inputs':data,'result':result},indent=2)+'\n',encoding='utf-8')
        print('Saved verified global comparison checkpoint',flush=True)
    tc=Q(tie['proof_inputs']['center'][6]);tr=Q(tie['proof_inputs']['radius'])
    cc=Q(threshold['proof_inputs']['center'][3]);cr=Q(threshold['proof_inputs']['radius'])
    band=tuple(map(Q,data['penalty_band']))
    assert band[0]<tc-tr<tc+tr<cc-cr<cc+cr<band[1]
    S,I=Q(data['S']),Q(data['I']);roots={}
    for code,label,low,high in [('++-+','common',Q(580,1000),Q(582,1000)),('++--','mixed',Q(571,1000),Q(573,1000))]:
        with stage('tail-uniform-stationary-branch',branch=label):
            _,T,B=[poly(p.as_expr().subs({s:S,importance:I})) for p in systems()[0,code]]
            equations=[2*B.diff(x)*T-B*T.diff(x) for x in VARS]
            box=[tuple(map(Q,p)) for p in data['boxes'][label]]
            panels=1 if label=='common' else 32
            roots[label]=[]
            for index in range(panels):
                part=tuple(band[0]+(band[1]-band[0])*Q(k,panels) for k in (index,index+1))
                center=[(lo+hi)/2 for lo,hi in box]
                localbox=box
                if panels>1:
                    hints=[]
                    for lv in (part[0],sum(part)/2,part[1]):
                        hint=sp.nsolve([p.as_expr().subs(ell,lv) for p in equations],VARS,center,prec=60,tol=sp.Float('1e-50'),maxsteps=100)
                        hints.append([sp.floor(z*10**25)/10**25 for z in hint])
                    padding=[Q(1,10**5),Q(1,10**6),Q(1,10**5)]
                    localbox=[(max(a,min(h[j] for h in hints)-padding[j]),min(b,max(h[j] for h in hints)+padding[j])) for j,(a,b) in enumerate(box)]
                    center=[(a+b)/2 for a,b in localbox]
                ratio,derivative,inner=uniform_root(equations,VARS,ell,center,localbox,part)
                assert all(0<lo<hi<1 for lo,hi in inner)
                assert all(a<=lo<hi<=b for (a,b),(lo,hi) in zip(box,inner))
                cover([T],inner+[part]);cover([B],inner+[part])
                cover([poly(d)*B-low*T],inner+[part]);cover([high*T-poly(d)*B],inner+[part])
                roots[label].append({'penalty_band':list(map(str,part)),'contraction_ratio':str(ratio),'box':[[str(a),str(b)] for a,b in inner]})
                print('Tail branch panel passed',label,index+1,'/',panels,flush=True)
            print('Tail branch exists throughout band',label,flush=True)
    result.update(scope='complete winner classification from below the internal exchange through disappearance and above',
                  uniform_branches=roots,ordered_global_counts=[2,4,2,4,2],
                  ordering='band_left < internal_exchange < disappearance < band_right',
                  limitation='Penalties below band_left are not covered; this is not a full ray.')
    return result

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--report',type=Path,required=True)
    p.add_argument('--checkpoint',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report path')
    with stage('unequal-exchange-tail'):
        tie,thash=read_certificate('unequal-internal-exchange-v4.json')
        threshold,chash=read_certificate('unequal-exchange-ray-threshold-v1.json')
        data=(json.loads(args.input.read_text())['proof_inputs'] if args.input else
              json.loads(args.checkpoint.read_text())['proof_inputs'] if args.checkpoint.exists() else prepare(tie,threshold))
        result=verify(data,tie,threshold,args.checkpoint)
        files=[Path(__file__),Path(__file__).with_name('check_unequal_internal_exchange.py'),Path(__file__).with_name('check_unequal_transition_bands.py'),
               Path(__file__).with_name('check_unequal_parameter_rectangle.py'),Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_symmetric_threshold_band.py'),Path(__file__).with_name('integer_bernstein_cover.py')]
        result.update(python=platform.python_version(),transition_sha256=thash,threshold_sha256=chash,
                      source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Certified uninterrupted exchange-to-disappearance tail',args.report,flush=True)
