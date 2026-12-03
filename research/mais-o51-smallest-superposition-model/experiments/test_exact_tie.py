from copy import deepcopy
from pathlib import Path
import json
import unittest
import sympy as sp
from check_exact_tie import verify

CERT=json.loads((Path(__file__).resolve().parents[1]/'certificates/exact-tie-three-fifths.json').read_text())


class TieWitness(unittest.TestCase):
    def test_exact_feasible_stationary_tie(self):
        result=verify(CERT)
        self.assertTrue(result['exact_equality_verified'])
        self.assertTrue(result['full_stationarity_verified'])
        self.assertFalse(result['global_optimality_verified'])

    def test_arbitrarily_close_wrong_lambda(self):
        cert=deepcopy(CERT)
        cert['lambda_coefficients'][-1]=str(sp.Rational(cert['lambda_coefficients'][-1])+sp.Rational(1,10**100))
        with self.assertRaises(ValueError):verify(cert)

    def test_wrong_bias(self):
        cert=deepcopy(CERT);cert['bias_coefficients']=['1/10']
        with self.assertRaises(ValueError):verify(cert)

    def test_no_real_root(self):
        cert=deepcopy(CERT);cert['polynomial_coefficients']=['1','0','1']
        with self.assertRaises(ValueError):verify(cert)

    def test_forged_global_flag_does_not_promote(self):
        cert=deepcopy(CERT);cert['global_optimality_verified']=True
        self.assertFalse(verify(cert)['global_optimality_verified'])


if __name__=='__main__':unittest.main(verbosity=2)
