"""Adversarial integration controls for audited completeness output and fallback."""
import copy,hashlib,json,sys
from pathlib import Path
from unittest.mock import patch
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from classification_contract import attach_values,annotate_boundaries,disappearance
import mais_classify_v3 as selector
from progress_log import stage

def phase(n,dimension=0,strong=1,axes=0):
    return {'configurations':'continuum' if n=='continuum' else 2*n+axes,'nonaxis_orbits':n,'axis_configurations':axes,
            'winning_cells':[{'kind':'nonaxis','strong_feature':strong,'physical_chambers':['++-+','++--'],'fiber_dimension':dimension} for _ in range(1 if n=='continuum' else n)]}

def three(left,at,right):
    return [{'penalty_cell':{'kind':'open_interval','lower':'0','upper':'1'},'phase':left,'events':{}},
            {'penalty_cell':{'kind':'point','value':'1'},'phase':at,'events':{}},
            {'penalty_cell':{'kind':'open_interval','lower':'1','upper':'+infinity'},'phase':right,'events':{}}]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/completeness-contract-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    with stage('audit-degenerate-transition-contract'):
        merged=annotate_boundaries(three(phase(2),phase(1),phase(2)))
        assert merged[1]['boundary_audit']['multiplicity_change']
        assert not merged[1]['events'] # regression: no named event flag required
        orientation=annotate_boundaries(three(phase(1,strong=1),phase(1,strong='equal'),phase(1,strong=2)))
        assert orientation[1]['boundary_audit']['label_change']
        continuous=annotate_boundaries(three(phase('continuum',1),phase('continuum',2),phase('continuum',1)))
        assert continuous[1]['boundary_audit']['dimension_change']
        coex=three(phase(1),phase(1,axes=2),phase(0,axes=2));assert disappearance(coex)=='1'
        bad=copy.deepcopy(coex);bad[-1]['phase']=phase(1,axes=2)
        try:disappearance(bad)
        except ValueError:pass
        else:raise AssertionError('Nonaxis winner above disappearance accepted')
    with stage('audit-minimum-value-contract'):
        bundle={'fixed_prefix':[],'free_variables':['lambda','value'],'cells':[{'truth':True,'section_flags':[False,True],'root_cell_indices':[2,1]}]}
        phases=[{'penalty_root_index':2,'winning_cells':[{'kind':'nonaxis','fiber_dimension':0,'graph_cell':0}]}]
        assert attach_values(bundle,phases)[0]['minimum_loss']['section_index']==1
        bad=copy.deepcopy(bundle);bad['cells'][0]['section_flags'][1]=False
        try:attach_values(bad,copy.deepcopy(phases))
        except ValueError:pass
        else:raise AssertionError('Continuous minimum-value fiber accepted')
    with stage('audit-proposal-failure-fallback'):
        calls=[]
        def backend(args,checkpoint,mode):
            calls.append(mode)
            if mode=='certificate':raise AssertionError('Deliberately rejected proposal')
            assert mode=='inverse';return {'status':'exact fallback reached'}
        with patch.object(selector,'previous_point',side_effect=backend):
            assert selector.point(['1/2','4/5','1/1000'],Path('unused'))['status']=='exact fallback reached'
        assert calls==['certificate','inverse']
        with patch.object(selector,'previous_point') as mock:
            try:selector.point(['0','1','1'],Path('unused'))
            except ValueError:pass
            else:raise AssertionError('Invalid domain accepted')
            mock.assert_not_called()
    output.write_text(json.dumps({'status':'verified focused completeness contract','degenerate_merger_reported':True,'orientation_change_reported':True,
        'continuous_dimension_change_reported':True,'false_threshold_tail_rejected':True,'false_value_fiber_rejected':True,
        'failed_proposal_reaches_exact_fallback':True,'invalid_domain_rejected_before_solver':True,
        'scope':'Adversarial output/control-flow checks; synthetic fibers are not claimed as MAIS occurrences.',
        'source_hashes':{str(p.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'solver/classification_contract.py',ROOT/'solver/mais_classify_v3.py',ROOT/'solver/complete_exact_ray_v3.py']}},indent=2)+'\n')
    print('VERIFIED completeness contract and false-claim controls',flush=True)
