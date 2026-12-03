from pathlib import Path
import sys
import unittest
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
from algebraic_coverage import check_rur, check_cover

x,y,z=sp.symbols('x y z')
def p(e):return sp.Poly(e,x,y,domain=sp.QQ)
def u(e):return sp.Poly(e,z,domain=sp.QQ)
def term(square,indices=(),coefficient=1):
    return {'coefficient':coefficient,'square':p(square),'constraints':list(indices)}
def leaf(*terms):return {'rule':'bound','terms':list(terms)}


class RootLifts(unittest.TestCase):
    def args(self):
        return dict(equations=[p((x*x-2)**2),p(y-x**3)],variables=(x,y),parameter_index=0,
                    polynomial=u(z*z-2),maps=[(u(z),u(1)),(u(z**3),u(1))],
                    relation_powers=[2,1,1],intervals=[(-2,-1),(1,2)])

    def test_all_repeated_common_roots(self):
        result=check_rur(**self.args())
        self.assertTrue(result['all_real_roots_covered'])
        self.assertEqual(result['real_root_count'],2)

    def test_missing_conjugate(self):
        args=self.args();args['intervals']=[(1,2)]
        with self.assertRaises(ValueError):check_rur(**args)

    def test_wrong_lift(self):
        args=self.args();args['maps'][1]=(u(z),u(1))
        with self.assertRaises(ValueError):check_rur(**args)

    def test_pole(self):
        args=self.args();args['maps'][1]=(u(z),u(z*z-2))
        with self.assertRaises(ValueError):check_rur(**args)

    def test_wrong_radical_power(self):
        args=self.args();args['relation_powers'][0]=1
        with self.assertRaises(ValueError):check_rur(**args)

    def test_hidden_second_lift(self):
        args=self.args();args.update(equations=[p(x*x-2),p((y-x)*(y+x))],
            maps=[(u(z),u(1)),(u(z),u(1))],relation_powers=[1,1,1])
        with self.assertRaises(ValueError):check_rur(**args)

    def test_nonexistent_lift_rejected(self):
        args=self.args();args['equations']=[p(1)]
        # Reverse ideal membership alone is vacuous for an empty zero set.
        with self.assertRaises(ValueError):check_rur(**args)

    def test_nonseparating_parameter(self):
        args=self.args();args['maps'][0]=(u(z*z),u(1))
        with self.assertRaises(ValueError):check_rur(**args)

    def test_empty_real_zero_set(self):
        args=self.args();args.update(equations=[p(x*x+1),p(y-x)],polynomial=u(z*z+1),
            maps=[(u(z),u(1)),(u(z),u(1))],relation_powers=[1,1,1],intervals=[])
        self.assertEqual(check_rur(**args)['real_root_count'],0)


class CompleteCovers(unittest.TestCase):
    def test_explicit_identity_without_elimination(self):
        tree={'rule':'bound','terms':[],'multipliers':[p(1)]}
        self.assertEqual(check_cover([p(x*x)],(x,y),[],p(x*x),tree),1)

    def test_corrupt_explicit_identity(self):
        tree={'rule':'bound','terms':[],'multipliers':[p(0)]}
        with self.assertRaises(ValueError):check_cover([p(x*x)],(x,y),[],p(x*x),tree)

    def test_vertical_stationary_component(self):
        # All of x=0, arbitrary y: no sampling of the free coordinate.
        self.assertEqual(check_cover([p(x*x)],(x,y),[],p(x*x),leaf()),1)

    def test_singular_union(self):
        # The two axes, including their singular intersection, are both covered.
        tree={'rule':'factor','left_factor':p(x),'right_factor':p(y),'power':2,
              'left':leaf(term(y)), 'right':leaf(term(x))}
        self.assertEqual(check_cover([p(x*x*y*y)],(x,y),[],p(x*x+y*y),tree),2)

    def test_missing_factor_branch(self):
        tree={'rule':'factor','left_factor':p(x),'right_factor':p(y),'power':2,'left':leaf()}
        with self.assertRaises(ValueError):check_cover([p(x*x*y*y)],(x,y),[],p(0),tree)

    def test_false_factorization(self):
        tree={'rule':'factor','left_factor':p(x),'right_factor':p(y),'power':1,
              'left':leaf(),'right':leaf()}
        with self.assertRaises(ValueError):check_cover([p(x*y-1)],(x,y),[],p(0),tree)

    def test_closed_sign_cover_includes_interface(self):
        tree={'rule':'sign','polynomial':p(x),'positive':leaf(term(x)),'negative':leaf(term(x))}
        self.assertEqual(check_cover([],(x,y),[],p(x*x),tree),2)

    def test_false_bound_at_interface(self):
        tree={'rule':'sign','polynomial':p(x),'positive':leaf(term(x)),'negative':leaf(term(x))}
        with self.assertRaises(ValueError):check_cover([],(x,y),[],p(x*x-1),tree)

    def test_nonnegative_constraint(self):
        self.assertEqual(check_cover([],(x,y),[p(x)],p(x*y*y),leaf(term(y,[0]))),1)

    def test_negative_coefficient(self):
        with self.assertRaises(ValueError):check_cover([],(x,y),[],p(-x*x),leaf(term(x,coefficient=-1)))

    def test_exact_empty_leaf(self):
        tree={'rule':'empty','terms':[term(1,[0]),term(1,[1])]}
        self.assertEqual(check_cover([],(x,y),[p(x),p(-x-1)],p(-100),tree),1)

    def test_false_empty_leaf(self):
        with self.assertRaises(ValueError):check_cover([],(x,y),[],p(0),{'rule':'empty','terms':[]})


if __name__=='__main__':unittest.main(verbosity=2)
