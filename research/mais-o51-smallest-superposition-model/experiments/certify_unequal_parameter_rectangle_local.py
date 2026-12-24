"""Checkpointed full-ray parameter rectangle with local derivative margins."""
import argparse,json,hashlib,platform
from pathlib import Path
from local_parameter_bernstein_margin import LocalRadiusAudit,controls
from expand_unequal_parameter_rectangle import fast_congruence
import check_unequal_parameter_rectangle as base
from progress_log import stage
Q=base.Q

def digest(data):return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def main(args):
    root=base.ROOT
    anchor=root/'certificates/unequal-three-fifths-ray.json'
    record=json.loads(anchor.read_text())
    assert record['S']=='3/5' and record['I']=='9/10' and len(record['panels'])==27
    assert Q(record['panels'][0]['penalty'][0])==0 and Q(record['panels'][-1]['penalty'][1])==Q(27,1000)
    assert all(Q(a['penalty'][1])==Q(b['penalty'][0]) for a,b in zip(record['panels'],record['panels'][1:]))
    files=[Path(__file__),Path(base.__file__),anchor,*[Path(__file__).with_name(name) for name in (
        'local_parameter_bernstein_margin.py','expand_unequal_parameter_rectangle.py','parameter_bernstein_margin.py',
        'integer_bernstein_cover.py','check_intermediate_disappearance.py','check_unequal_jump_rectangle.py',
        'check_unequal_three_fifths_threshold.py')]]
    hashes={p.relative_to(root).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    controls()
    audit=LocalRadiusAudit((*base.VARS,base.ell),base.PARAMS,(Q(3,5),Q(9,10)),shape_radii=(1,1,1,Q(27,1000)))
    base.congruence=fast_congruence
    completed=0;threshold_done=False
    if args.checkpoint.exists():
        saved=json.loads(args.checkpoint.read_text())
        assert saved['source_hashes']==hashes
        state=saved['state'];assert digest(state)==saved['state_sha256']
        assert state['outer_radius']==str(audit.outer)
        audit.radius=Q(state['radius']);audit.restrictions=state['restrictions'];audit.leaves=state['leaves']
        completed=state['completed_panels'];threshold_done=state['threshold_done']
        assert 0<=completed<=27 and (threshold_done or completed==0)
        print('Resuming',completed,'panels, radius',audit.decimal_radius(),flush=True)
    def save():
        state={'radius':str(audit.radius),'outer_radius':str(audit.outer),'restrictions':audit.restrictions,
               'leaves':audit.leaves,'completed_panels':completed,'threshold_done':threshold_done}
        args.checkpoint.write_text(json.dumps({'status':'partial','state':state,'state_sha256':digest(state),'source_hashes':hashes},indent=2)+'\n',encoding='utf-8')
    if not threshold_done:
        with stage('local-uniform-threshold'):base.threshold(audit)
        threshold_done=True;save()
    for index in range(completed,27):
        with stage('local-uniform-ray-panel',index=index,total=27):base.panel(audit,record['panels'][index],index)
        completed=index+1;save()
        print('CHECKPOINT',completed,'of 27 panels, radius',audit.decimal_radius(),flush=True)
    radius=audit.decimal_radius()
    from importlib.metadata import version
    result={'status':'verified','scope':'threshold and full ray rectangle','panels':completed,'radius':str(radius),
            'outer_derivative_radius':str(audit.outer),'rectangle':{str(x):[str(c-radius),str(c+radius)] for x,c in base.CENTER.items()},
            'restrictions':audit.restrictions,'exclusion_leaves':audit.leaves,'source_hashes':hashes,
            'python':platform.python_version(),'versions':{p:version(p) for p in ('sympy','numpy')},
            'false_sign_rejected':True,'false_nonlinear_parameter_claim_rejected':True}
    args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('VERIFIED complete local-derivative rectangle, radius',radius,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkpoint',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report')
    with stage('full-local-parameter-rectangle'):main(args)
