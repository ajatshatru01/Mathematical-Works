"""Exact boundary and malformed-certificate tests, without the research harness."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import json
import unittest
from check_axis_family import verify

BASE = json.loads((Path(__file__).resolve().parents[1]/'certificates/axis-family-example.json').read_text())


class AxisFamily(unittest.TestCase):
    def test_equality_and_above(self):
        for lam in ('5/48','1','100000000000000000000'):
            cert=deepcopy(BASE);cert['params']['lambda']=lam
            self.assertTrue(verify(cert)['global_optimality_verified'])

    def test_just_below_and_false_historical_target(self):
        for lam in ('1/100', str(Fraction(5,48)-Fraction(1,10**100))):
            cert=deepcopy(BASE);cert['params']['lambda']=lam
            self.assertFalse(verify(cert)['global_optimality_verified'])

    def test_unequal_importance_and_sparse_boundary(self):
        for S in (Fraction(1,1000000), Fraction(1,2), 1-Fraction(1,10**30)):
            for I in (Fraction(1,5),Fraction(5)):
                cert=deepcopy(BASE);mu=(1-S)/2
                value=min(1,I)*((1-S)/3-mu*mu)
                cert['params']={'S':str(S),'I':str(I),'lambda':str(value)}
                cert['axis_value']=str(value)
                rows=((1,0,0,mu),(-1,0,0,mu)) if I<1 else ((0,1,mu,0),(0,-1,mu,0))
                cert['minimizers']=[[str(x) for x in row] for row in rows]
                self.assertTrue(verify(cert)['global_optimality_verified'])

    def test_bad_domain(self):
        for key, value in [('S','0'),('S','1'),('I','0'),('lambda','0'),('lambda','-1')]:
            cert=deepcopy(BASE);cert['params'][key]=value
            with self.assertRaises(ValueError): verify(cert)

    def test_inexact_and_expression_inputs(self):
        for value in (0.5,'0.5','sqrt(2)','1/0',True):
            cert=deepcopy(BASE);cert['params']['S']=value
            with self.assertRaises(ValueError): verify(cert)

    def test_wrong_value(self):
        cert=deepcopy(BASE);cert['axis_value']='1/10'
        with self.assertRaises(ValueError): verify(cert)

    def test_missing_sign_partner(self):
        cert=deepcopy(BASE);cert['minimizers'].pop()
        with self.assertRaises(ValueError): verify(cert)

    def test_duplicate(self):
        cert=deepcopy(BASE);cert['minimizers'].append(cert['minimizers'][0])
        with self.assertRaises(ValueError): verify(cert)

    def test_wrong_bias(self):
        cert=deepcopy(BASE);cert['minimizers'][0][2]='1/100'
        with self.assertRaises(ValueError): verify(cert)

    def test_unknown_schema_and_fields(self):
        cert=deepcopy(BASE);cert['schema']='trust-me'
        with self.assertRaises(ValueError): verify(cert)
        cert=deepcopy(BASE);cert['certified']=True
        with self.assertRaises(ValueError): verify(cert)


if __name__ == '__main__': unittest.main(verbosity=2)
