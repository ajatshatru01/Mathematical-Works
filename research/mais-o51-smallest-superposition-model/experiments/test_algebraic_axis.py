from pathlib import Path
from copy import deepcopy
import json
import sys
import unittest
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from mais_global_replay import verify
CERT=json.loads((ROOT/'certificates/algebraic-axis-example.json').read_text())


class AlgebraicAxis(unittest.TestCase):
    def test_irrational_parameters_exact_threshold(self):
        report=verify(CERT)
        self.assertTrue(report['global_optimality_verified'])
        self.assertTrue(report['minimizer_set_complete'])
        self.assertEqual(len(report['minimizers']),2)

    def test_just_below_threshold(self):
        cert=deepcopy(CERT)
        cert['parameters']['lambda'][-1]=str(-sp.Rational(1,24)-sp.Rational(1,10**100))
        with self.assertRaises(ValueError):verify(cert)

    def test_wrong_conjugate(self):
        cert=deepcopy(CERT);cert['root']['interval']=['-2','-1']
        with self.assertRaises(ValueError):verify(cert)

    def test_equal_importance_has_four_minimizers(self):
        cert=deepcopy(CERT);cert['parameters']['I']=['1']
        self.assertEqual(len(verify(cert)['minimizers']),4)

    def test_axis_attainment_not_assumed(self):
        cert=deepcopy(CERT);cert['minimum']=['0']
        with self.assertRaises(ValueError):verify(cert)


if __name__=='__main__':unittest.main(verbosity=2)
