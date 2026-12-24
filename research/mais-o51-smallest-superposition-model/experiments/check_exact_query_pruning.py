"""Focused exact pruning, exchange and heterogeneous-phase regression checks."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from check_physical_event_logic import ExchangeGraph
from critical_graph_events import PhysicalEvents
from exact_graph_cells_v2 import decompose,partial_truth
from exact_event_cells import atom,both,either,forall,exists
from threshold_cells import rational
from progress_log import stage

class FiniteGraph(ExchangeGraph):
    def minimum(self,z,s,i,l):return both(self.domain(s,i,l),atom(z))
    def axis(self,z,s,i):return atom(z-1)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/exact-query-pruning-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    records=[]
    for name,kind,l,expected in [('exchange','exchange',sp.Integer(1),True),('no_exchange','exchange',sp.Rational(1,2),False),
                               ('tie','tie',sp.Integer(1),True),('isolated','nonisolated',sp.Integer(1),False)]:
        with stage('pruned-event-query',case=name):
            result=decompose(PhysicalEvents(FiniteGraph()).event(kind,sp.Rational(1,2),sp.Rational(1,2),l))
            assert len(result['cells'])==1 and result['cells'][0]['truth'] is expected
        records.append({'case':name,'truth':expected})
    label={'strong_feature':1,'physical_chambers':['++-+','++--']}
    for number,expected in ((2,True),(1,False)):
        with stage('pruned-phase-query',orbits=number):
            result=decompose(PhysicalEvents(FiniteGraph()).phase([label]*number,False,sp.Rational(1,2),sp.Rational(1,2),sp.Integer(1)))
            assert len(result['cells'])==1 and result['cells'][0]['truth'] is expected
        records.append({'case':'exact_orbit_count','requested':number,'truth':expected})
    x,y=sp.symbols('x y')
    assert partial_truth(either(atom(x),atom(y)),(x,),(rational(1),)) is None
    assert partial_truth(both(atom(x),atom(y)),(x,),(rational(1),)) is False
    assert partial_truth(either(atom(x),atom(y)),(x,),(rational(0),)) is True
    for formula,expected in ((forall((x,),exists((y,),atom(y-x))),True),(exists((x,),forall((y,),atom(y-x))),False)):
        result=decompose(formula);assert result['cells'][0]['truth'] is expected
    output.write_text(json.dumps({'status':'verified focused synthetic exact-query controls','records':records,
        'partial_undecided_preserved':True,'alternating_quantifiers_checked':True,
        'scope':'Logic/backend controls, not full-model phase enumeration',
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/exact_graph_cells_v2.py',ROOT/'solver/critical_graph_events.py']}},indent=2)+'\n')
    print('VERIFIED pruned event, phase-count and alternating-quantifier controls',flush=True)
