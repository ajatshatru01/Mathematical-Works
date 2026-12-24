from pathlib import Path
from copy import deepcopy
import json
import unittest
from check_coexistence_cover import replay,verify_candidate
from fractions import Fraction as Q
import coexistence_replay_kernel as k

ROOT=Path(__file__).resolve().parents[1]


class CoverGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert=json.loads((ROOT/'certificates/coexistence-three-fifths-cover.json').read_text())

    def test_missing_whole_region(self):
        bad=dict(self.cert,trees=[])
        with self.assertRaises(ValueError):replay(bad)

    def test_wrong_window(self):
        bad=deepcopy(self.cert);bad['root'][0]='1/10'
        with self.assertRaises(ValueError):replay(bad)

    def test_wrong_threshold(self):
        bad=dict(self.cert,upper='1')
        with self.assertRaises(ValueError):replay(bad)

    def test_unresolved_region_cannot_be_ignored(self):
        bad=dict(self.cert,trees=[dict(self.cert['trees'][0],positive={'leaf':'pending'})])
        with self.assertRaises(ValueError):replay(bad)

    def test_missing_child(self):
        bad=dict(self.cert,trees=[dict(self.cert['trees'][0],positive={'axis':0,'cut':'1','left':{}})])
        with self.assertRaises(ValueError):replay(bad)

    def test_certified_root_inside_convex_box(self):
        self.assertTrue(verify_candidate()['full_stationarity_verified'])

    def test_zero_gradient_combination_cannot_exclude(self):
        bounds=k.LOCAL
        box=tuple(Q(e) for pair in bounds[:2] for e in pair)
        brackets=[list(pair) for pair in bounds[2:]]
        # Widen the bias brackets until their endpoint signs are certified.
        for power in (4,3,2):
            brackets=[[str(Q(pair[0])-Q(1,10**power)),str(Q(pair[1])+Q(1,10**power))] for pair in bounds[2:]]
            try:data=k.gradient_data(box,-1,brackets)
            except ValueError:continue
            self.assertTrue(k.linear_gradient(data,['0']*4).contains(0));return
        self.fail('No test bias bracket certified')


if __name__=='__main__':unittest.main(verbosity=2)
