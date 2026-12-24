"""Validate assembled ray output, exact event roots, duality and negative controls."""
import argparse,copy,json,sys,hashlib
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from certified_low_ray_v2 import validate,dual,select,decode
from check_unequal_internal_exchange import contraction
from progress_log import stage
Q=sp.Rational


def root_check(event):
    equations=list(map(decode,event['equations']));box=[tuple(map(Q,p)) for p in event['box']]
    center=[(a+b)/2 for a,b in box];radii=[(b-a)/2 for a,b in box]
    assert len(set(radii))==1 and radii[0]>0
    return contraction(equations,center,radii[0])


def verify(path):
    record=json.loads(path.read_text());assert record['assembler_sha256']==hashlib.sha256((ROOT/'solver/certified_low_ray_v2.py').read_bytes()).hexdigest()
    validate(record);events=[]
    for name,event in record['events'].items():
        with stage('replay-output-event-root',event_id=name):root_check(event)
        events.append(name)
    queries=[]
    for penalty in ('T','A','C'):
        query=select(record,penalty);queries.append({'penalty':penalty,'winners':[x['name'] for x in query['winners']],
                                                    'configurations':query['cell']['configurations']})
    comparisons=[]
    for folder,penalty,expected in [('mais-exact-low-preexchange-v3','1/2000','high'),
                                    ('mais-exact-low-common-v1','1/1000','low'),
                                    ('mais-exact-low-affine-v1','1/250','affine')]:
        p=ROOT/'experiments/output'/folder/'report.json';point=json.loads(p.read_text())
        query=select(record,penalty);assert len(query['winners'])==1 and query['winners'][0]['name']==expected
        family=query['winners'][0]['reconstruction']
        assert query['cell']['configurations']==point['configurations']
        assert family['physical_chambers']==point['physical_chambers'] and family['strong_feature']==point['strong_feature']
        lo,hi=map(Q,point['shape_root']['box'][0])
        if expected=='high':assert lo>Q(9,10)
        if expected=='low':assert hi<Q(7,10)
        comparisons.append({'penalty':penalty,'winner':expected,'fresh_point_report_sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
    swapped=dual(record);assert dual(swapped)==record
    for penalty in ('1/2000','1/1000','1/250','1'):
        physical=str(Q(penalty)/Q(record['parameters']['I']))
        original=select(record,penalty);other=select(swapped,physical)
        assert original['cell']==other['cell']
        for left,right in zip(original['winners'],other['winners']):
            a,b=left['reconstruction'],right['reconstruction']
            assert a['weights']==list(reversed(b['weights'])) and a['biases']==list(reversed(b['biases']))
            assert b['strong_feature']==3-a['strong_feature']
    rejected=[]
    mutations=[]
    bad=copy.deepcopy(record);bad['ordered_cells'][3]['configurations']=4;mutations.append(('double_counted_interface',bad))
    bad=copy.deepcopy(record);del bad['families']['common']['root_selection']['panels'][1];mutations.append(('missing_penalty_panel',bad))
    bad=copy.deepcopy(record);bad['events']['T'],bad['events']['A']=bad['events']['A'],bad['events']['T'];mutations.append(('reversed_event_order',bad))
    for name,bad in mutations:
        try:validate(bad)
        except AssertionError:rejected.append(name)
        else:raise AssertionError('Accepted '+name)
    bad=copy.deepcopy(record['events']['A'])
    for bound in bad['box'][-1:]:bound[:]=[str(Q(x)+Q(1,10**6)) for x in bound]
    try:root_check(bad)
    except ValueError:rejected.append('displaced_serialized_event_root')
    else:raise AssertionError('Accepted displaced serialized root')
    event=record['events']['T'];lo,hi=map(Q,event['box'][-1]);mid=str((lo+hi)/2)
    try:select(record,mid)
    except ValueError:rejected.append('decimal_center_treated_as_exact_event')
    else:raise AssertionError('Near-event rational was silently classified')
    print('PASSED 3 event roots, 3 fresh-point comparisons, feature duality and',len(rejected),'negative controls',flush=True)
    return {'status':'verified assembled-ray output checks','scope':'Fresh event root replay and structural checks; global interval exclusions inherited. Not unrestricted ray-selector validation.',
            'input_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'events':events,'event_queries':queries,
            'point_comparisons':comparisons,'duality_involution_passed':True,'false_claims_rejected':rejected,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,required=True);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('certified-ray-output-validation'):
        report=verify(args.input);args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
