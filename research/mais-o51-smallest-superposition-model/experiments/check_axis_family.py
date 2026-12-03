"""Standard-library-only replay of the T11 global axis family, for rational inputs.

CLI: python experiments/check_axis_family.py certificates/axis-family-example.json
This checks the hypotheses and full minimizer set of the analytic T11 theorem.
It does not re-prove T11 or infer results below its threshold.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import json
import re


def q(value):
    if not isinstance(value, str) or not re.fullmatch(r'-?\d+(?:/[1-9]\d*)?', value):
        raise ValueError('Rationals must be integer or fraction strings')
    return Fraction(value)


def verify(cert):
    if not isinstance(cert, dict) or set(cert) != {'schema', 'params', 'axis_value', 'minimizers'}:
        raise ValueError('Invalid axis certificate fields')
    if cert['schema'] != 'mais-rational-axis-v1':
        raise ValueError('Unknown axis certificate schema')
    if not isinstance(cert['params'], dict) or set(cert['params']) != {'S','I','lambda'}:
        raise ValueError('Invalid parameters')
    S, I, lam = (q(cert['params'][k]) for k in ('S','I','lambda'))
    if not (0 < S < 1 and I > 0 and lam > 0):
        raise ValueError('Require 0<S<1, I>0, lambda>0')
    mu = (1-S)/2
    variance = (1-S)/3-mu*mu
    threshold = min(Fraction(1), I)*variance
    if q(cert['axis_value']) != threshold:
        raise ValueError('Incorrect axis value')
    rows = cert['minimizers']
    if not isinstance(rows, list) or any(not isinstance(row, list) or len(row) != 4 for row in rows):
        raise ValueError('Minimizers must be rows [w1,w2,b1,b2]')
    actual = [tuple(map(q, row)) for row in rows]
    expected = set()
    if I <= 1: expected.update(((1,0,0,mu),(-1,0,0,mu)))
    if I >= 1: expected.update(((0,1,mu,0),(0,-1,mu,0)))
    if len(actual) != len(set(actual)) or set(actual) != expected:
        raise ValueError('Incorrect or incomplete axis minimizer list')
    established = lam >= threshold
    return {'status': 'VERIFIED_BY_T11' if established else 'UNRESOLVED',
            'global_optimality_verified': established,
            'params': [str(S),str(I),str(lam)],
            'axis_value': str(threshold), 'minimizers': [[str(x) for x in row] for row in sorted(expected)],
            'reason': 'T11 bound, including equality, and exact axis classification' if established
                      else 'Below T11 threshold: a full global exclusion certificate is required'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.certificate.read_text(encoding='utf-8'))), indent=2))
