"""Focused activation, continuous-fiber and zero-penalty closure controls."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from check_exact_query_pruning import FiniteGraph
from critical_graph_events import PhysicalEvents
from exact_event_cells import atom,both
from exact_graph_cells_v2 import decompose
from progress_log import stage

class SeamGraph(FiniteGraph):
    def candidate(self,x,z,s,i,l):
        sg,a,t,b,e=x
        return both(atom(sg+1),atom(a-2),atom(t-1),atom(b-l),atom(e-sp.Rational(1,10)),atom(z))

class ContinuousGraph(FiniteGraph):
    def candidate(self,x,z,s,i,l):
        sg,a,t,b,e=x
        return both(atom(sg+1),atom(a-2),atom(t-1,'>='),atom(sp.Rational(3,2)-t,'>='),
                    atom(b-sp.Rational(1,10)),atom(e-sp.Rational(1,10)),atom(z))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/exceptional-event-labels-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    half=sp.Rational(1,2);one=sp.Integer(1);records=[]
    cases=[]
    for corner,expected in ((2,True),(3,False)):
        cases.append((f'chamber_change_corner_{corner}',PhysicalEvents(SeamGraph()).event('chamber-change',half,half,one,corner),expected))
    cases.append(('continuous_winning_fiber',PhysicalEvents(ContinuousGraph()).event('nonisolated',half,half,one),True))
    ev=PhysicalEvents(SeamGraph());label={'strong_feature':1,'physical_chambers':['++-+','++--']}
    cases.append(('zero_penalty_phase_closure',ev.closure(lambda s,i,l:ev.phase([label],False,s,i,l),half,half,sp.Integer(0)),True))
    for name,formula,expected in cases:
        with stage('exceptional-event-label',case=name):
            result=decompose(formula);assert result['cells'][0]['truth'] is expected
        records.append({'case':name,'truth':expected})
    output.write_text(json.dumps({'status':'verified focused synthetic boundary controls','records':records,'scope':'Tests predicate semantics, not occurrence of these exceptional phenomena in MAIS.',
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/critical_graph_events.py',ROOT/'solver/exact_graph_cells_v2.py']}},indent=2)+'\n')
    print('VERIFIED activation, continuum and zero-penalty closure controls',flush=True)
