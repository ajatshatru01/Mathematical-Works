"""Physical restricted-family controls for the event-predicate layer."""
from pathlib import Path
import sys
from unittest.mock import patch
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
import disappearance_selector as ds
import unequal_phase_events as pe
from exact_event_cells import solve

def verify():
    Q=sp.Rational
    s,i=Q(3,5),Q(7,8)
    point={ds.R:Q(6,5),ds.H:Q(1,10),ds.J:Q(1,6)}
    debt,charts=ds.build(s,i,'ray')
    chart=next(c for c in charts if c.codes==('++-+','++-+'))
    tests=[test for x,p in point.items() for test in ((x-p,'>='),(p-x,'>='))]
    restricted=ds.Chamber(chart.codes,tests,chart.boundary.subs(point),chart.scale_numerator.subs(point),debt)
    def fixed_build(*args):
        return debt,[restricted]
    with patch.object(pe,'build',fixed_build):
        def truth(f):
            result,=solve(f)
            return result['truth']
        assert truth(pe.Events().phase(1,chart.codes,1,s,i,Q(1,1000)))
        assert not truth(pe.Events().phase(2,chart.codes,1,s,i,Q(1,1000)))
        assert not truth(pe.Events().phase(1,chart.codes,2,s,i,Q(1,1000)))
        assert truth(pe.Events().event('interface',s,i,Q(1,1000),corner=3))
        assert not truth(pe.Events().event('tie',s,i,Q(1,1000)))
    print('Restricted physical phase, false multiplicity, false orientation, interface and no-tie predicates passed.')

if __name__=='__main__':
    verify()
