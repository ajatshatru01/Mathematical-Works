from pathlib import Path
from copy import deepcopy
import sys
import unittest
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'));sys.path.insert(0,str(ROOT/'algebraic'))
import mais_global_replay as replay
from unified_loss import chamber_loss
from check_fully_active_lifts import verify as active_lifts


def base():
    return {'schema':'mais-72-sector-global-v1',
            'root':{'polynomial':['1','0'],'interval':['-1','1']},
            'parameters':{'S':['1/2'],'I':['1'],'lambda':['1/100']},
            'minimum':['5/48'],'witness':{'type':'axis'},
            'sectors':{f'{s}:{c1}:{c2}':{'rule':'bound','terms':[]}
                       for s,c1,c2 in replay.SECTORS}}


class SourceBinding(unittest.TestCase):
    def test_exactly_72_closed_sectors(self):
        self.assertEqual(len(replay.SECTORS),72)
        self.assertEqual(len(set(replay.SECTORS)),72)

    def test_missing_region_rejected_before_replay(self):
        cert=base();cert['sectors'].pop(next(iter(cert['sectors'])))
        with self.assertRaisesRegex(ValueError,'72 sectors'):replay.verify(cert)

    def test_parameters_and_attainment(self):
        cert=base();root,S,I,lam,bound=replay.parameters(cert)
        self.assertEqual(replay.check_witness(root,S,I,lam,bound,cert['witness']),'axis')
        with self.assertRaises(ValueError):replay.check_witness(root,S,I,lam,bound+1,cert['witness'])

    def test_inadmissible_algebraic_parameters(self):
        cert=base();cert['parameters']['S']=['1']
        with self.assertRaises(ValueError):replay.parameters(cert)

    def test_exact_nonaxis_attainment_does_not_imply_global(self):
        cert=base();root,S,I,lam,_=replay.parameters(cert)
        # The rational witness from the exact search-window proof.
        A=T=sp.Rational(39,50);B=sp.Rational(7,48)
        value=2*chamber_loss(S,A,-T,B,'++-+')+2*lam*T*T
        witness={'type':'non_axis','sign':-1,'a':['39/50'],'t':['39/50'],
                 'b1':['7/48'],'b2':['7/48']}
        self.assertEqual(replay.check_witness(root,S,I,lam,value,witness),'non_axis')
        with self.assertRaises(ValueError):replay.check_witness(root,S,I,lam,value-sp.Rational(1,10**100),witness)

    def test_false_axis_global_certificate_fails(self):
        # A full set of empty proof leaves is not a coverage proof.
        cert=base()
        # First dead/dead sector has the exact derivative 4*lambda*t and no
        # non-axis stationary points, so an ideal computation might prove it.
        # Test a known nonempty fully-active source directly to avoid a long
        # proof search masquerading as a fast adversarial test.
        root,S,I,lam,bound=replay.parameters(cert)
        E,H,N=replay.reconstruct(root,S,I,lam,bound,(1,'++++','++++'))
        from algebraic_coverage import check_cover
        with self.assertRaises(ValueError):check_cover(E,replay.VARIABLES,H,N,{'rule':'bound','terms':[]})

    def test_safe_polynomial_codec(self):
        with self.assertRaises(ValueError):replay.multivariate([{'coefficient':'1','powers':[-1]*6}])
        with self.assertRaises(ValueError):replay.rational_text('sqrt(2)')

    def test_two_actual_common_root_certificates(self):
        for sign in (-1,1):
            result=active_lifts(sign)
            self.assertTrue(result['all_real_roots_covered'])
            self.assertEqual(result['axis_gap'],'5/1048')

    def test_all_source_objectives_and_gradients(self):
        cert=base();root,S,I,lam,bound=replay.parameters(cert)
        a,t,b1,b2,_,r=replay.VARIABLES
        # Compare every reconstructed rational numerator with the independent
        # truncated-power moment formula, including derivatives on interfaces.
        scalar={}
        for sign,c1,c2 in replay.SECTORS:
            for alpha,b,code in ((a,b1,c1),(t*t/a,b2,c2)):
                key=(sign,alpha,b,code)
                if key not in scalar:scalar[key]=chamber_loss(S,alpha,sign*t,b,code)
            L=scalar[(sign,a,b1,c1)]+I*scalar[(sign,t*t/a,b2,c2)]+2*lam*t*t
            E,H,target=replay.reconstruct(root,S,I,lam,bound,(sign,c1,c2))
            D=12*a**3*t**5
            self.assertEqual(sp.cancel(target.as_expr()-D*(L-bound)),0)
            for equation,variable,factor in zip(E[:4],(a,t,b1,b2),(a,t,1,1)):
                self.assertEqual(sp.cancel(equation.as_expr()-factor*D*sp.diff(L,variable)),0)
            self.assertEqual(len(H),12)


if __name__=='__main__':unittest.main(verbosity=2)
