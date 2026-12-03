"""Exact counterexample to the historical curve-sampling completeness claim."""
from pathlib import Path
import sys
import unittest
import sympy as sp
from flint import arb
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algebraic'))
from exact_elim import _analyze_pos_dim_curve, _sample_pos_dim_curve, ExactAlgebraicEnv


class SingularReplay(unittest.TestCase):
    def test_vertical_stationary_curve_is_not_empty(self):
        a,t,b1,b2=sp.symbols('a t b1 b2',real=True)
        loss=(t-sp.Rational(1,2))**2+(b1-1)**2+(b2-2)**2
        witness={a:1,t:sp.Rational(1,2),b1:1,b2:2}
        self.assertEqual([sp.diff(loss,z).subs(witness) for z in (a,t,b1,b2)],[0]*4)
        args=(ExactAlgebraicEnv.from_inputs('1/2','1','1/100'),-1,'++++','++++',
              t-sp.Rational(1,2),sp.Poly(b1-1,b1),sp.Poly(b2-2,b2),
              sp.diff(loss,a),sp.diff(loss,t),loss,
              sp.Rational(1,4),sp.Rational(3,4),sp.Rational(1,2),sp.Rational(4),arb(1),arb(2))
        sample=_sample_pos_dim_curve(*args)
        self.assertEqual(sample['components'],[])
        self.assertEqual(sample['status'],'UNVERIFIED_SAMPLES')
        self.assertEqual(_analyze_pos_dim_curve(*args)['status'],'UNRESOLVED')


if __name__=='__main__':unittest.main(verbosity=2)
