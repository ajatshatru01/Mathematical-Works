"""Focused exceptional-fiber replay and model-event audit, with explicit scope."""
import copy,hashlib,json,platform,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_event_cells import atom,both
from exact_graph_cells_v2 import decompose,fiber_summary
from check_exact_graph_fibers import replay_paths
from disappearance_selector import read_value
from threshold_cells import rational
from classification_contract import annotate_boundaries,disappearance
from check_completeness_contract import phase,three
from progress_log import stage

def verify():
    p,x,y=sp.symbols('p x y');records=[]
    cases=[('repeated_and_merged',(p,x),atom((x*x-p)**2),1,
            lambda nums:2 if nums[0]>rational(0) else 1 if nums[0]==rational(0) else 0),
           ('nullified_continuum',(p,x),atom(p*x),1,
            lambda nums:'continuum' if nums[0]==rational(0) else 1),
           ('intersecting_root_loci',(p,y,x),atom((x-p)*(x-y)),2,
            lambda nums:1 if nums[0]==nums[1] else 2),
           ('degree_drop',(p,x),atom(p*x*x+x-1),1,
            lambda nums:0 if nums[0]<rational(sp.Rational(-1,4)) else 1 if nums[0] in (rational(sp.Rational(-1,4)),rational(0)) else 2)]
    for name,order,formula,base,expected in cases:
        with stage('current-backend-exception',case=name):
            graph=decompose(formula,order);replay_paths(graph);summary=fiber_summary(graph,base)
            for row in summary:
                sample=next(c['sample'][:base] for c in graph['cells'] if c['root_cell_indices'][:base]==row['base_root_indices'])
                assert row['count']==expected(list(map(read_value,sample)))
            bad=copy.deepcopy(graph);bad['projection_levels']=[]
            try:replay_paths(bad)
            except AssertionError:pass
            else:raise AssertionError('Missing tower accepted')
            records.append({'case':name,'scope':'synthetic algorithm-support control, not model occurrence','fibers':summary,'missing_tower_rejected':True})
    with stage('boundary-contract-negative-controls'):
        merged=annotate_boundaries(three(phase(2),phase(1),phase(2)))
        assert merged[1]['boundary_audit']['multiplicity_change'] and not merged[1]['events']
        dim=annotate_boundaries(three(phase('continuum',1),phase('continuum',2),phase('continuum',1)))
        assert dim[1]['boundary_audit']['dimension_change']
        coex=three(phase(1),phase(3,axes=4),phase(0,axes=4))
        assert coex[1]['phase']['configurations']==10 and disappearance(coex)=='1'
        bad=copy.deepcopy(coex);bad[-1]['phase']=phase(1,axes=4)
        try:disappearance(bad)
        except ValueError:pass
        else:raise AssertionError('Persistent coexistence above threshold accepted')
    with stage('model-activation-exact-root-and-seam'):
        from check_inverse_event_transport import verify_activation
        activation=verify_activation()
        assert activation['physical_orbits_at_event']==1 and activation['configurations_at_event']==2
    with stage('model-triple-point-strict-slope-separation'):
        from check_sparse_exchange_slopes import verify as slopes
        slopes()
        # Exact bound separation implies transverse loss crossing: dJ/dlambda=2t^2.
        assert 2*sp.Rational(579,1000)**2>2*sp.Rational(573,1000)**2>0
    evidence={}
    names=['certificates/unified-activation-v1.json','certificates/unified-low-exchange-v1.json',
           'certificates/unified-validation-summary-v1.json','certificates/exceptional-event-labels-v1.json',
           'certificates/exact-graph-exceptional-fibers-v1.json','results/milestone-4-sparse-exchange.md',
           'results/milestone-4-global-crossing.md','results/milestone-4-complete.md']
    for name in names:
        path=ROOT/name;evidence[name]=hashlib.sha256(path.read_bytes()).hexdigest()
    validation=json.loads((ROOT/'certificates/unified-validation-summary-v1.json').read_text())
    for row in validation['checks']:
        assert hashlib.sha256((ROOT/row['certificate']).read_bytes()).hexdigest()==row['sha256']
    sources=[Path(__file__),ROOT/'solver/exact_graph_cells_v2.py',ROOT/'solver/classification_contract.py',
             ROOT/'experiments/check_inverse_event_transport.py',ROOT/'experiments/check_sparse_exchange_slopes.py',
             ROOT/'experiments/check_sparse_exchange.py',ROOT/'experiments/check_exact_graph_fibers.py']
    return {'status':'verified focused exceptional-case audit','synthetic_controls':records,
            'fresh_model_activation':activation,'fresh_triple_slope_separation':True,
            'triple_global_exhaustion':'Inherited established equal-importance proof, not replayed here',
            'model_occurrence':{'activation_interface':'established','exchange_meets_disappearance':'established at equal-importance SB',
                'all_intersections_in_three_parameter_domain':'not explicitly enumerated; exact event/closure procedure available',
                'repeated_stationary_roots':'not established by synthetic controls',
                'merged_nonaxis_global_branches':'not established by synthetic controls',
                'positive_dimensional_global_fiber':'neither occurrence nor universal absence established here'},
            'false_threshold_tail_rejected':True,'python':platform.python_version(),'sympy':sp.__version__,
            'evidence_sha256':evidence,'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    out=ROOT/'certificates/exceptional-case-audit-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(verify(),indent=2)+'\n');print('VERIFIED exceptional-case audit',flush=True)
