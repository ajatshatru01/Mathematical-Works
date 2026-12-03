"""Compact domain at the exact three-fifths axis/non-axis tie."""
from pathlib import Path
from fractions import Fraction as Q
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from check_coexistence_tail import verify as verify_tail
from check_exact_tie import verify as verify_tie
import coexistence_replay_kernel as k
UPPER=Q(7,75)
WINDOW=(Q(1,1024),Q(2),Q(1,1024),Q(12))


def verify():
    tie=json.loads((ROOT/'certificates/exact-tie-three-fifths.json').read_text())
    verify_tie(tie)
    verify_tail(json.loads((ROOT/'certificates/coexistence-tail-positivity.json').read_text()))
    if not k.regularization()>k.point('333/10000'):
        raise ValueError('Tail regularization assumption failed')
    if not 2*Q(333,10000)*WINDOW[1]**2>UPPER:
        raise ValueError('Large-interference exclusion failed')
    if not Q(2,15)*(WINDOW[3]-1)**2/(WINDOW[3]+1)**2>UPPER:
        raise ValueError('Large-signal exclusion failed')
    return {'window':list(map(str,WINDOW)),'upper':str(UPPER),
            'scope':'All oriented non-axis global minimizers, both signs; axes retained'}


if __name__=='__main__':print(json.dumps(verify(),indent=2))
