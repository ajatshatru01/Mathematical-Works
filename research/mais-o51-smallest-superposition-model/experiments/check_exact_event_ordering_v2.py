"""Exact merging of event partitions, including algebraic roots and intervals."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from complete_exact_ray_v2 import merge
from exact_event_cells import atom
from exact_graph_cells_v2 import decompose
from disappearance_selector import real_input
from progress_log import stage

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/exact-event-ordering-v2.json'
    if output.exists():raise RuntimeError('Fresh report required')
    x=sp.Symbol('penalty');ray=decompose(atom(x,'>'),(x,))
    phases=[{'penalty_root_index':2,'configurations':2,'axis_configurations':0,'nonaxis_orbits':1}]
    with stage('exact-event-partition-merging'):
        events={name:decompose(formula,(x,)) for name,formula in [('rational_tie',atom(x-1)),('algebraic_interface',atom(x*x-2)),('persistent_event',atom(x-2,'>'))]}
        merged=merge(ray,phases,events);assert len(merged)==7
        points=[r for r in merged if r['penalty_cell']['kind']=='point']
        values=[real_input(r['penalty_cell']['value'])[1] for r in points]
        assert values[0]<values[1]<values[2]
        assert points[0]['events']['rational_tie'] and not points[0]['events']['algebraic_interface']
        assert points[1]['events']['algebraic_interface'] and not points[1]['events']['rational_tie']
        assert merged[-1]['events']['persistent_event'] and all(not r['events']['persistent_event'] for r in merged[:-1])
        try:merge(ray,[],events)
        except ValueError:pass
        else:raise AssertionError('Incomplete ray accepted')
    output.write_text(json.dumps({'status':'verified focused ordering control','scope':'Partition merging, not a MAIS ray classification','ordered_cells':merged,'false_incomplete_ray_rejected':True,
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/complete_exact_ray_v2.py']}},indent=2)+'\n')
    print('VERIFIED exact rational/algebraic event ordering and persistent intervals',flush=True)
