from pathlib import Path
from copy import deepcopy
import subprocess
import sys
import unittest
from check_global_certificate import verify_global_certificate

CERT={'certified':True,'status':'AXIS_ONLY_OPTIMAL',
      'params':{'S':'1/2','I':'1','lam':'5/48'},'axis_value':'5/48',
      'global_minimizers':[dict(type='AXIS',**dict(zip(('w1','w2','b1','b2'),row)))
        for row in [('1','0','0','1/4'),('-1','0','0','1/4'),
                    ('0','1','1/4','0'),('0','-1','1/4','0')]]}


class LegacyGuards(unittest.TestCase):
    def test_analytic_axis_route(self):
        self.assertTrue(verify_global_certificate(CERT)['verified'])

    def test_unknown_minimizer(self):
        cert=deepcopy(CERT);cert['global_minimizers'].append({'type':'UNVERIFIED_EXTRA'})
        with self.assertRaises(ValueError):verify_global_certificate(cert)

    def test_false_axis_claim(self):
        cert=deepcopy(CERT);cert['params']['lam']='1/100'
        self.assertFalse(verify_global_certificate(cert)['verified'])

    def test_wrong_equal_importance_bias(self):
        cert=deepcopy(CERT);cert['global_minimizers'][0]['b1']='1'
        self.assertFalse(verify_global_certificate(cert)['verified'])

    def test_optimized_python_rejected(self):
        proc=subprocess.run([sys.executable,'-O','-c',
            'from check_global_certificate import verify_global_certificate; verify_global_certificate({})'],
            cwd=Path(__file__).resolve().parent,capture_output=True,text=True)
        self.assertNotEqual(proc.returncode,0)
        self.assertIn('Run without Python optimization',proc.stderr)


if __name__=='__main__':unittest.main(verbosity=2)
