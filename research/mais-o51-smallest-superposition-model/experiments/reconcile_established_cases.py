"""Consolidate exact case correspondence, keeping inherited exclusions explicit."""
import hashlib,json,sys,platform
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage
Q=sp.Rational
seen={}
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def load(rel):
    path=ROOT/rel;seen[rel]=digest(path);return json.loads(path.read_text())
def pinned(rel,expected):
    assert digest(ROOT/rel)==expected,rel
    seen[rel]=expected
def sources(obj):
    for key in ('source_hashes','core_input_hashes'):
        for rel,h in obj.get(key,{}).items():
            pinned(rel if '/' in rel else 'solver/'+rel,h)

def verify():
    with stage('independent-fixed-suite-provenance'):
        suite=load('certificates/global-suite-replay.json')
        for row in suite['results']:
            assert row['global_optimality_verified']
            pinned('experiments/output/'+row['report'],row['report_sha256'])
        for name in ('milestone2-bundle-v2','asymmetric-fifth-bundle-v1','third-3987-bundle-v1',
                     'unequal-four-fifths-bundle-v1','coexistence-three-fifths-bundle-v1'):
            bundle=load('certificates/'+name+'.json')
            for row in bundle['files']:pinned(row['path'],row['sha256'])
        fixed=load('certificates/independent-fixed-root-reconciliation-v1.json');sources(fixed)
        symmetric=load('certificates/symmetric-case-reconciliation-v1.json');sources(symmetric)
        assert len(fixed['records'])==3 and len(symmetric['records'])==2
        assert [r['configurations'] for r in fixed['records']]==[4,4,2]
        assert [r['configurations'] for r in symmetric['records']]==[2,6]
    with stage('anchor-and-dual-exact-comparison'):
        ray=load('certificates/unequal-three-fifths-ray-replay.json');sources(ray)
        x=load('experiments/output/generic-certified-anchor-point-v2/report.json')
        y=load('experiments/output/mais-exact-dual-anchor-v2/report.json');sources(y)
        pinned('solver/certified_point.py',x['source_sha256'])
        assert x['parameters']==['3/5','9/10','1/100'] and y['parameters']==['3/5','10/9','1/90']
        assert x['configurations']==y['configurations']==2
        assert x['strong_feature']==1 and y['strong_feature']==2
        assert x['physical_chambers']==y['physical_chambers']==['++-+','++-+']
        assert x['shape_root']['box']==y['shape_root']['box']
        variables=sp.symbols('d f g');loc=dict(zip(('d','f','g'),variables))
        def expr(text):return sp.sympify(text,locals=loc)
        for a,b in zip(x['shape_root']['equations'],y['shape_root']['equations']):
            assert sp.Poly(expr(a),*variables).monic()==sp.Poly(expr(b),*variables).monic()
        assert sp.cancel(expr(x['scale_expression'])-expr(y['scale_expression']))==0
        delta=sp.cancel(expr(y['minimum_loss_expression'])-Q(10,9)*expr(x['minimum_loss_expression']))
        assert delta==0
        assert sp.cancel(expr(y['minimum_loss_expression'])-expr(x['minimum_loss_expression']))!=0
        assert x['false_root_rejected'] and y['false_root_rejected']
    with stage('whole-ray-event-sparse-and-exception-reconciliation'):
        summary=load('certificates/unified-validation-summary-v1.json')
        for row in summary['checks']:
            pinned(row['certificate'],row['sha256']);assert row['exit_code']==0
        low=load('certificates/certified-low-ray-output-v2.json')
        check=load('certificates/certified-low-ray-output-check-v1.json')
        pinned('certificates/certified-low-ray-output-v2.json',check['input_sha256'])
        pinned('experiments/check_certified_low_ray_output.py',check['source_sha256'])
        assert len(check['point_comparisons'])==3 and check['duality_involution_passed']
        for row,folder in zip(check['point_comparisons'],('mais-exact-low-preexchange-v3','mais-exact-low-common-v1','mais-exact-low-affine-v1')):
            pinned('experiments/output/'+folder+'/report.json',row['fresh_point_report_sha256'])
        for event,name,count,chambers in [('T','unified-low-exchange-v1',4,['++-+','++-+']),('A','unified-activation-v1',2,['++-+','++++'])]:
            report=load('certificates/'+name+'.json')
            cell=next(c for c in low['ordered_cells'] if c.get('event')==event)
            assert cell['configurations']==report['configurations']==count
            assert all(o['physical_chambers']==chambers and o['strong_feature']==1 for o in report['winning_orbits'])
            fresh=report['fresh_global_certificate']
            assert fresh['false_event_root_rejected'] and fresh['false_Bernstein_sign_rejected'] and fresh['false_uniform_band_rejected']
        assert len(check['false_claims_rejected'])==5
        for name in ('participating-sparse-output-v1','unequal-sparse-all-rays-v1','inverse-event-transport-v2','completeness-assembled-ray-v1','completeness-model-correspondence-v1'):
            obj=load('certificates/'+name+'.json');sources(obj)
        sparse=load('certificates/participating-sparse-output-v1.json')
        assert [r['configurations'] for r in sparse['results']]==[2,2]
        assert sparse['results'][0]['shape_root']==sparse['results'][1]['shape_root']
    return {'status':'verified reconciliation of established case families',
      'scope':'Exact root and representation correspondence plus pinned independent global evidence. Not unrestricted selector execution on every case or a new global-cover replay.',
      'fixed_global_cases':5,'fresh_original_physical_root_replays':3,'fresh_symmetric_root_transports':2,
      'anchor_dual_exact_equations_scale_value_and_labels':True,
      'low_ray_order_counts_three_point_comparisons_and_two_fresh_global_events':True,
      'sparse_participating_point_dual_and_all_ray_provenance':True,
      'equal_importance_diagram':'Universal symmetric identity; asymmetric stationary-chart correspondence and feature-swap multiplicities, with global comparisons inherited from the established diagram.',
      'negative_controls':'Wrong penalties, objective, family counts and omitted dual value rescaling; inherited event/cover/interface false-claim rejections hash-checked.',
      'deferred':['Unrestricted full anchor-ray selector benchmark (Milestone 7)','Fresh replay of every historical global cover from the final export','Final master theorem and independent release audit'],
      'source_hashes':{Path(__file__).relative_to(ROOT).as_posix():digest(Path(__file__))},
      'evidence_sha256':seen,'python':platform.python_version(),'sympy':sp.__version__}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    out=ROOT/'certificates/established-case-reconciliation-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(verify(),indent=2)+'\n')
    print('VERIFIED established-case reconciliation',flush=True)
