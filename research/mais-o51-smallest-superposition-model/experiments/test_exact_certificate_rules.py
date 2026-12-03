"""Run directly: python experiments/test_exact_certificate_rules.py."""
from pathlib import Path
import sys
import unittest
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'solver'))
from exact_certificate_rules import (IsolatedRoot, zero_at_root,
    rational_value_equal, selected_roots_equal, check_component_identity)

x, y = sp.symbols('x y')
def p(e): return sp.Poly(e, x, domain=sp.QQ)
def m(e): return sp.Poly(e, x, y, domain=sp.QQ)


class ExactRules(unittest.TestCase):
    def setUp(self):
        self.root = IsolatedRoot(p(x*x-2), sp.Rational(1), sp.Rational(2))

    def test_selected_root_exists_and_unique(self):
        self.root.checked()

    def test_no_root(self):
        with self.assertRaises(ValueError): IsolatedRoot(p(x*x+1), -1, 1).checked()

    def test_two_roots(self):
        with self.assertRaises(ValueError): IsolatedRoot(p(x*x-2), -2, 2).checked()

    def test_root_endpoint(self):
        with self.assertRaises(ValueError): IsolatedRoot(p(x-1), 1, 2).checked()

    def test_inexact_endpoint(self):
        with self.assertRaises(ValueError): IsolatedRoot(p(x*x-2), 1.0, 2).checked()

    def test_repeated_root(self):
        root = IsolatedRoot(p((x-1)**4), 0, 2)
        self.assertTrue(zero_at_root(root, p(x-1)))

    def test_exact_tie(self):
        self.assertTrue(rational_value_equal(self.root, p(x*x), p(1), p(2), p(1)))

    def test_close_is_not_equal(self):
        self.assertFalse(rational_value_equal(self.root, p(2), p(1),
                         p(2+sp.Rational(1, 10**100)), p(1)))

    def test_pole_even_with_cancelled_numerator(self):
        with self.assertRaises(ValueError):
            rational_value_equal(self.root, p(x*x-2), p(x*x-2), p(1), p(1))

    def test_same_polynomial_different_root(self):
        self.assertFalse(selected_roots_equal(self.root, IsolatedRoot(p(x*x-2), -2, -1)))

    def test_shared_selected_root(self):
        self.assertTrue(selected_roots_equal(self.root, IsolatedRoot(p((x*x-2)*(x-4)), 1, 2)))

    def component(self, **updates):
        args = dict(generators=[m(x*x+y*y-1)], numerator=m(x*x+y*y),
                    denominator=m(1), value=1, identity_multipliers=[m(1)],
                    inverse=m(1), inverse_multipliers=[m(0)], witness=[1,0])
        args.update(updates)
        return check_component_identity(**args)

    def test_constant_on_circle_is_not_global_proof(self):
        result = self.component()
        self.assertTrue(result['constant_value_verified'])
        self.assertFalse(result['global_optimality_verified'])
        self.assertFalse(result['exhaustiveness_verified'])

    def test_false_component_value(self):
        with self.assertRaises(ValueError): self.component(value=2)

    def test_false_nonempty_witness(self):
        with self.assertRaises(ValueError): self.component(witness=[0,0])

    def test_component_pole(self):
        with self.assertRaises(ValueError):
            self.component(numerator=m(x), denominator=m(x), identity_multipliers=[m(0)])

    def test_empty_real_component(self):
        with self.assertRaises(ValueError):
            self.component(generators=[m(x*x+y*y+1)], numerator=m(x*x+y*y+2))

    def test_singular_set_identity(self):
        result = self.component(generators=[m(x*x*y*y)], numerator=m(1+x*x*y*y), witness=[0,0])
        self.assertTrue(result['constant_value_verified'])


if __name__ == '__main__': unittest.main(verbosity=2)
