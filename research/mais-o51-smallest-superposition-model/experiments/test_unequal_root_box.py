from pathlib import Path
from copy import deepcopy
import json
import sys
import unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from interval_stationary_replay import verify
CERT=json.loads((ROOT/'certificates/unequal-four-fifths-root-box.json').read_text())


class ThirdBox(unittest.TestCase):
    def test_verified_local_root(self):
        report=verify(CERT)
        self.assertTrue(report['root_existence_verified'])
        self.assertTrue(report['root_uniqueness_in_box_verified'])
        self.assertTrue(report['strict_local_minimum_verified'])
        self.assertFalse(report['global_optimality_verified'])

    def test_wrong_regularization(self):
        cert=deepcopy(CERT);cert['parameters']['lambda']='1/10'
        with self.assertRaises(ValueError):verify(cert)

    def test_wrong_chamber(self):
        cert=deepcopy(CERT);cert['chambers']=['++++','++++']
        with self.assertRaises(ValueError):verify(cert)

    def test_inexact_bound(self):
        cert=deepcopy(CERT);cert['box'][0][0]=0.9
        with self.assertRaises(ValueError):verify(cert)

    def test_axis_box(self):
        cert=deepcopy(CERT);cert['box'][1]=['0','1/100']
        with self.assertRaises(ValueError):verify(cert)


if __name__=='__main__':unittest.main(verbosity=2)
