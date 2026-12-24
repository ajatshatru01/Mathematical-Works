"""Actual complete production ray through the proved axis-region reduction."""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from complete_exact_ray_v4 import run
from disappearance_selector import read_value
from threshold_cells import rational
from progress_log import stage

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/completeness-assembled-ray-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    with stage('actual-assembled-axis-ray'):
        report=run('3/5','1/50')
        assert report['backend']=='proved participation-bound axis ray'
        assert report['disappearance_threshold']=='0'
        assert len(report['ordered_ray'])==1
        row=report['ordered_ray'][0];phase=row['phase']
        assert row['penalty_cell']=={'kind':'open_interval','lower':'0','upper':'+infinity'}
        assert phase['configurations']==phase['axis_configurations']==2 and phase['nonaxis_orbits']==0
        assert len(row['events'])==20 and not any(row['events'].values())
        for winner in phase['winning_cells']:
            cell=report['winning_graph']['cells'][winner['graph_cell']]
            values=list(map(read_value,cell['sample']))
            assert values[1]==rational('7/3750')
            assert values[2]==rational(0) and values[3]==rational(1) and values[4]==rational(0)
            assert values[5]==rational(0) and values[6]==rational('1/5')
        assert phase['minimum_loss']['variable']=='value'
    report.update(scope='Actual complete production assembly for an analytically proved axis-only ray; does not claim an unrestricted non-axis ray projection was executed.',
        source_hashes={str(p.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'solver/complete_exact_ray_v4.py',ROOT/'solver/axis_ray_reduction.py',ROOT/'solver/classification_contract.py']})
    output.write_text(json.dumps(report,indent=2)+'\n')
    print('VERIFIED actual assembled complete ray, exact loss, all axes and twenty empty event sets',flush=True)
