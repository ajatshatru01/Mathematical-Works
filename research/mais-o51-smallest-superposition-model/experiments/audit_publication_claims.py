"""Adversarial audit; never modifies the submitted certificates."""
from pathlib import Path
import json
import sys
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'experiments'))
sys.path.insert(0, str(ROOT / 'algebraic'))
from check_global_certificate import verify_global_certificate
from unified_loss import chamber_loss

S = sp.Rational(1, 2)
a = sp.Rational(1, 2)
b = sp.Symbol('b', real=True)
left = chamber_loss(S, a, a, b, '-+++')
right = chamber_loss(S, a, a, b, '++++')
assert left.subs(b, 0) == right.subs(b, 0) == sp.Rational(5, 96)
assert sp.diff(left, b).subs(b, 0) == sp.diff(right, b).subs(b, 0) == 0
assert sp.diff(left, b, 2).subs(b, 0) == sp.Rational(3, 2)
assert sp.diff(right, b, 2).subs(b, 0) == 2
print('CONFIRMED: sublevel stationary minimum at b=0 has no ordinary second derivative.')

# The report omits q from the ---+ sum-of-squares identity.
f = chamber_loss(S, sp.S.One, sp.S.One, -sp.S.One, '---+')
lhs = 12 * (f - sp.Rational(5, 48)) / S
assert lhs == sp.Rational(1, 2)
print('CONFIRMED: printed ---+ SOS has LHS=1/2, RHS=1 at S=1/2,a=beta=1,b=-1.')

# Deliberately false synthetic claim: axes are optimal at lambda=1/100.
# A previously certified rational witness strictly beats them.
fake = json.loads((ROOT / 'certificates/slice-half-1-lam_loc.json').read_text())
fake['params']['lam'] = '1/100'
fake.pop('sector_reports', None)
fake.pop('t_cut', None)
fake.pop('t_cut_route', None)
result = verify_global_certificate(fake)
assert result['verified'] is False and result['status'] == 'UNRESOLVED'
aa, zz, cc = sp.S.One, -sp.Rational(1, 10), sp.Rational(1, 100)
loss = (chamber_loss(S, aa, zz, sp.Rational(1, 40), '++-+')
        + chamber_loss(S, cc, zz, sp.Rational(109, 400), '++++')
        + sp.Rational(1, 50)*aa*cc)
assert loss - sp.Rational(5, 48) == -sp.Rational(4741, 30720000)
print('PASS: repaired replay refuses false AXIS_ONLY_OPTIMAL claim at lambda=1/100.')
print('Exact counter-witness gap:', loss-sp.Rational(5,48))
fake['params']['lam'] = '1/5'
assert verify_global_certificate(fake)['verified'] is True
fake['global_minimizers'][0]['b1'] = '1'
assert verify_global_certificate(fake)['verified'] is False
print('PASS: exact T11 route accepts genuine axis regime and rejects incorrect axis biases.')
