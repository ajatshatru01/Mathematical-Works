"""Each target cover leaf type must reject a deliberately unsupported claim."""
from pathlib import Path
from copy import deepcopy
import json
import unittest
from check_target_bias_cover import replay

ROOT=Path(__file__).resolve().parents[1]


class TargetLeafRejections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cover=json.loads((ROOT/'certificates/target-bias-cover.json').read_text())
        cls.scalar=json.loads((ROOT/'certificates/target-scalar-cover.json').read_text())

    def bad_leaf(self,node):
        # Preserve the complete box inventory; corrupt only the FIRST sign proof.
        bad=dict(self.cover)
        bad['trees']=list(self.cover['trees'])
        bad['trees'][0]=dict(bad['trees'][0],positive=node)
        with self.assertRaises((ValueError,ArithmeticError)):
            replay(bad,self.scalar)

    def test_false_orientation(self):self.bad_leaf({'leaf':'outside_orientation'})
    def test_false_scalar_bound(self):self.bad_leaf({'leaf':'scalar','lower':'1000000'})
    def test_false_loss_bound(self):self.bad_leaf({'leaf':'loss','brackets':[['0','0'],['0','0']]})
    def test_false_gradient_bound(self):self.bad_leaf({'leaf':'gradient','brackets':[['0','0'],['0','0']]})
    def test_false_local_claim(self):self.bad_leaf({'leaf':'local','brackets':[['0','0'],['0','0']]})
    def test_false_bias_cover(self):self.bad_leaf({'leaf':'positive_bias_cover','coordinate':2,'tree':{}})
    def test_unknown_leaf(self):self.bad_leaf({'leaf':'trusted_by_generator'})


if __name__=='__main__':unittest.main(verbosity=2)
