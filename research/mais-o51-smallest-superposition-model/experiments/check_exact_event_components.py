"""Focused one-sided closure, tie and count tests, avoiding a combined projection."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from check_exact_query_pruning import FiniteGraph
from critical_graph_events import PhysicalEvents
from exact_graph_cells_v2 import decompose,partial_truth
from exact_event_cells import atom,both,either,forall,exists
from threshold_cells import rational
from progress_log import stage

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/exact-event-components-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    records=[]
    for t,side,expected in ((sp.Integer(1),-1,True),(sp.Integer(1),1,False),(sp.Rational(3,2),-1,False),(sp.Rational(3,2),1,True)):
        with stage('one-sided-event-component',interference=str(t),side=side):
            ev=PhysicalEvents(FiniteGraph());formula=ev.near((sp.Integer(-1),sp.Integer(2),t,sp.Rational(1,10),sp.Rational(1,10)),sp.Rational(1,2),sp.Rational(1,2),sp.Integer(1),side)
            result=decompose(formula);assert result['cells'][0]['truth'] is expected
        records.append({'interference':str(t),'side':side,'truth':expected})
    for kind,expected in (('tie',True),('nonisolated',False)):
        with stage('event-fiber-component',kind=kind):
            result=decompose(PhysicalEvents(FiniteGraph()).event(kind,sp.Rational(1,2),sp.Rational(1,2),sp.Integer(1)))
            assert result['cells'][0]['truth'] is expected
        records.append({'kind':kind,'truth':expected})
    label={'strong_feature':1,'physical_chambers':['++-+','++--']}
    for number,expected in ((2,True),(1,False)):
        with stage('finite-phase-component',orbits=number):
            result=decompose(PhysicalEvents(FiniteGraph()).phase([label]*number,False,sp.Rational(1,2),sp.Rational(1,2),sp.Integer(1)))
            assert result['cells'][0]['truth'] is expected
        records.append({'requested_orbits':number,'truth':expected})
    x,y=sp.symbols('x y')
    assert partial_truth(either(atom(x),atom(y)),(x,),(rational(1),)) is None
    assert partial_truth(both(atom(x),atom(y)),(x,),(rational(1),)) is False
    assert partial_truth(either(atom(x),atom(y)),(x,),(rational(0),)) is True
    for formula,expected in ((forall((x,),exists((y,),atom(y-x))),True),(exists((x,),forall((y,),atom(y-x))),False)):
        assert decompose(formula)['cells'][0]['truth'] is expected
    output.write_text(json.dumps({'status':'verified focused synthetic components','records':records,'scope':'Exact one-sided closure, tie, finite multiplicity, nonisolated-fiber rejection and partial evaluation. Combined exchange benchmark not required by these component checks.',
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/critical_graph_events.py',ROOT/'solver/exact_graph_cells_v2.py']}},indent=2)+'\n')
    print('VERIFIED eight event components and partial-evaluation controls',flush=True)
