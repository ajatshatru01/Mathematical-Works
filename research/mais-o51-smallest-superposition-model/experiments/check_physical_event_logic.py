"""Focused closure/event logic controls; synthetic winner graphs, not MAIS claims."""
import hashlib,json,sys
from itertools import count
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from critical_graph_events import PhysicalEvents
from exact_event_cells import atom,both,either
from exact_graph_cells import decompose
from progress_log import stage

class ExchangeGraph:
    def __init__(self):self.serial=count()
    def fresh(self,label,n=1):return tuple(sp.Symbol(f'{label}_{next(self.serial)}') for _ in range(n))
    def domain(self,s,i,l):return atom(l,'>')
    def candidate(self,x,z,s,i,l):
        sg,a,t,b,e=x
        return both(atom(sg+1),atom(a-2),atom(b-sp.Rational(1,10)),atom(e-sp.Rational(1,10)),atom(z),
                    either(both(atom(1-l,'>='),atom(t-1)),both(atom(l-1,'>='),atom(t-sp.Rational(3,2)))))
    def winner(self,*args):return self.candidate(*args)
    def axis(self,z,s,i):return atom(1)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/physical-event-logic-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    records=[]
    for name,kind,penalty,expected in [('exchange','exchange',sp.Integer(1),True),('no_exchange','exchange',sp.Rational(1,2),False),
                                      ('tie','tie',sp.Integer(1),True),('isolated_fiber','nonisolated',sp.Integer(1),False)]:
        with stage('physical-event-logic',case=name):
            ev=PhysicalEvents(ExchangeGraph());formula=ev.event(kind,sp.Rational(1,2),sp.Rational(1,2),penalty)
            result=decompose(formula)
            assert len(result['cells'])==1 and result['cells'][0]['truth'] is expected
            records.append({'case':name,'expected':expected,'resolved':result['cells'][0]['truth']})
    output.write_text(json.dumps({'status':'verified synthetic event-logic controls','records':records,
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/critical_graph_events.py',ROOT/'solver/exact_graph_cells.py']}},indent=2)+'\n')
    print('VERIFIED four exact event-logic controls',flush=True)
