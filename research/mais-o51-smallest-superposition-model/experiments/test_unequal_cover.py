from pathlib import Path
from copy import deepcopy
import json
import unittest
from check_unequal_cover import replay,verify_candidate
from fractions import Fraction as Q
import unequal_replay_kernel as k

ROOT=Path(__file__).resolve().parents[1]


class CoverGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert=json.loads((ROOT/'certificates/unequal-four-fifths-cover.json').read_text())

    def test_missing_whole_region(self):
        bad=dict(self.cert,trees=[])
        with self.assertRaises(ValueError):replay(bad)

    def test_wrong_window(self):
        bad=deepcopy(self.cert);bad['root'][0]='1/10'
        with self.assertRaises(ValueError):replay(bad)

    def test_wrong_threshold(self):
        bad=dict(self.cert,upper='1')
        with self.assertRaises(ValueError):replay(bad)

    def test_feature_swap_cannot_discard_orientation(self):
        bad=dict(self.cert,trees=[dict(self.cert['trees'][0],positive={'leaf':'outside_orientation'})])
        with self.assertRaises(ValueError):replay(bad)

    def test_unresolved_region_cannot_be_ignored(self):
        bad=dict(self.cert,trees=[dict(self.cert['trees'][0],positive={'leaf':'pending'})])
        with self.assertRaises(ValueError):replay(bad)

    def test_missing_child(self):
        bad=dict(self.cert,trees=[dict(self.cert['trees'][0],positive={'axis':0,'cut':'1','left':{}})])
        with self.assertRaises(ValueError):replay(bad)

    def test_certified_root_inside_convex_box(self):
        self.assertTrue(verify_candidate()['root_existence_verified'])

    def test_zero_gradient_combination_cannot_exclude(self):
        cert=json.loads((ROOT/'certificates/unequal-four-fifths-root-box.json').read_text())
        box=tuple(Q(e) for i in (1,0) for e in cert['box'][i])
        brackets=[[str(Q(pair[0])-Q(1,10**9)),str(Q(pair[1])+Q(1,10**9))]
                  for pair in cert['box'][2:]]
        data=k.gradient_data(box,-1,brackets)
        self.assertTrue(k.linear_gradient(data,['0']*4).contains(0))


if __name__=='__main__':unittest.main(verbosity=2)
