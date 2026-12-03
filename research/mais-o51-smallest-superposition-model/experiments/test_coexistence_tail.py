from pathlib import Path
from copy import deepcopy
import json,unittest
import sympy as sp
from check_coexistence_tail import verify
from rational_bernstein import coefficients,bisect,replay


class TailChecks(unittest.TestCase):
    def test_actual_certificate(self):
        self.assertEqual(verify(self.cert)['bernstein_leaves'],28)

    @classmethod
    def setUpClass(cls):
        cls.cert=json.loads((Path(__file__).resolve().parents[1]/'certificates/coexistence-tail-positivity.json').read_text())

    def test_missing_sign(self):
        bad=deepcopy(self.cert);bad['trees']=bad['trees'][:2]
        with self.assertRaises(ValueError):verify(bad)

    def test_false_leaf(self):
        bad=deepcopy(self.cert);bad['trees'][0]['tree']={'positive':True}
        with self.assertRaises(ValueError):verify(bad)

    def test_wrong_lambda(self):
        bad=dict(self.cert,lambda_lower='0')
        with self.assertRaises(ValueError):verify(bad)

    def test_boundary_zero_rejected(self):
        x=sp.Symbol('x');d,v=coefficients(sp.Poly(x*x,x),[(-1,1)])
        with self.assertRaises(ValueError):replay(d,v,{'positive':True})
        d,v=coefficients(sp.Poly(0,x),[(0,1)])
        with self.assertRaises(ValueError):replay(d,v,{'positive':True})

    def test_subdivision_matches_independent_substitution(self):
        x,y=sp.symbols('x y');p=sp.Poly(x**3-2*x*y+y*y+3,x,y)
        d,v=coefficients(p,[(-2,4),(-1,3)])
        left,right=bisect(d,v,0)
        self.assertEqual(left,coefficients(p,[(-2,1),(-1,3)])[1])
        self.assertEqual(right,coefficients(p,[(1,4),(-1,3)])[1])

    def test_bernstein_basis_reconstructs_exact_polynomial(self):
        x,y,u,v=sp.symbols('x y u v')
        p=sp.Poly(x**3-2*x*y+y*y+3,x,y)
        degrees,values=coefficients(p,[(-2,4),(-1,3)])
        reconstructed=0
        for index,coefficient in values.items():
            term=sp.Rational(coefficient)
            for n,k,z in zip(degrees,index,(u,v)):
                term*=sp.binomial(n,k)*z**k*(1-z)**(n-k)
            reconstructed+=term
        expected=p.as_expr().subs({x:-2+6*u,y:-1+4*v},simultaneous=True)
        self.assertEqual(sp.expand(reconstructed-expected),0)


if __name__=='__main__':unittest.main(verbosity=2)
