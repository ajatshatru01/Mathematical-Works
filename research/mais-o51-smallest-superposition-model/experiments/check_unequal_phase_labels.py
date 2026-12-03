"""Exact controls for phase labels; these are explicitly restricted families."""
from pathlib import Path
import sys
from unittest.mock import patch
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
import disappearance_selector as ds
from unequal_phase_atlas import atlas,phase
from threshold_cells import rational
from exact_phase_certificates import exact_F

def verify():
    Q=sp.Rational
    s,i=Q(3,5),Q(7,8)
    r,h,j=ds.SHAPE
    point={r:Q(6,5),h:Q(1,10),j:Q(1,6)}
    def reconstruction(t):
        return exact_F(s,t*point[r],-t,t*point[h])+i*exact_F(s,t/point[r],-t,t*point[j])
    K=(1+i)*(1-s)/3
    axis=i*((1-s)/3-(1-s)**2/4)
    A=sp.cancel((reconstruction(2)-2*reconstruction(1)+K)/2)
    B=sp.cancel((K+A-reconstruction(1))/2)
    cutoff=sp.cancel((B*B/(K-axis)-A)/2)
    assert cutoff>0
    original=ds.build
    def selected(s0,i0,mode,lam=ds.L):
        debt,charts=original(s0,i0,mode,lam)
        case=next(c for c in charts if c.codes==('++-+','++-+'))
        tests=[test for x,p in point.items() for test in ((x-p,'>='),(p-x,'>='))]
        return debt,[ds.Chamber(case.codes,tests,case.boundary.subs(point),B,debt)]
    with patch.object(ds,'build',selected):
        row,=ds.run(str(s),str(i),'point',str(cutoff/2))
        node,=row['nonaxis']
        assert node['strong_feature']==1 and node['interfaces']==[[],[3]]
        assert phase(row)['has_activation_interface']
        assert row['nonaxis_orbits']==1 and row['configurations']==2
        assert ds.read_value(row['minimum_loss'])==rational(K-B*B/(A+cutoff))
        physical,=ds.run(str(s),str(1/i),'point',str(cutoff/(2*i)))
        assert physical['nonaxis'][0]['strong_feature']==2
        assert physical['nonaxis'][0]['physical_interfaces']==[[3],[]]
        assert ds.read_value(physical['minimum_loss'])==rational((K-B*B/(A+cutoff))/i)
        region,=atlas(str(s),str(i))
        assert any(x['phase']['configurations']==4 for x in region['ordered_ray'])
        assert any('section_equations' in x['penalty_cell'] for x in region['ordered_ray'])
    # Unrestricted exact axis region, including the feature-swap labels/value.
    region,=atlas('3/5','1/50')
    assert all(x['phase']['configurations']==2 and not x['phase']['winning_fibers'] for x in region['ordered_ray'])
    print('Passed exact interface, weight ordering, loss, swap, atlas, and axis-region controls.')

if __name__=='__main__':
    verify()
