"""Use the historical numerical center only as a hint; this does not certify it."""
from pathlib import Path
import json
import sys
import sympy as sp
from flint import arb
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))


if __name__=='__main__':
    old=json.loads((ROOT/'certificates/global-asym-1_5-1.json').read_text())
    point=old['global_minimizers'][0]
    centers=[sp.Rational(str(float(arb(point[k]).mid())))
             for k in ('a_interval','t_interval','b1_interval','b2_interval')]
    radius=sp.Rational(1,10**9)
    cert={'schema':'mais-rational-stationary-box-v1',
          'parameters':{'S':'1/5','I':'1','lambda':'1/200'},'sign':point['sign'],
          'chambers':point['chambers'],
          'box':[[str(c-radius),str(c+radius)] for c in centers]}
    path=ROOT/'certificates/asymmetric-fifth-root-box.json'
    path.write_text(json.dumps(cert,indent=2)+'\n')
    print('Saved discovery hint; independent root replay is required.')
