"""Exact, deterministic checks of issues found in the 2026-11-27 review."""
import platform
import sympy as sp

S, I, k, t, z = sp.symbols('S I k t z', real=True)
q = 1-S
v = q/3-q**2/4
a = 1+k*z
c = z**2/a
u = (1-t)*z
F1 = ((1-a)**2+z**2)*v + (t*z-(1-a+z)*q/2)**2
F1 -= q*u**3*(4*S*a**2+q*(a+1)*u)/(12*a**2*z)
series = sp.series(F1+I*v*((1-c)**2+z**2), z, 0, 4).removeO().expand()
C = series.coeff(z, 2)+I*v
ks = sp.solve(sp.diff(C,k),k)[0]
Cr = sp.simplify(C.subs(k,ks))
R = sp.sqrt(12*S**4+4*S**3-3*S**2+2*S+1)
printed = (1-S+4*S**2-R)/(4*S*(1-S))
corrected = -printed
assert sp.simplify(sp.diff(Cr,t).subs(t,corrected)) == 0
bad = sp.simplify(printed.subs(S,sp.Rational(1,2)))
assert bad < 0
assert sp.simplify(sp.diff(Cr,t).subs({S:sp.Rational(1,2),t:bad})) != 0
assert sp.simplify(sp.diff(series.coeff(z,3),I)-2*v*k) == 0
print('DISPROVED printed theta positivity/stationarity:', bad)
print('VERIFIED corrected theta satisfies quadratic-coefficient stationarity')
print('VERIFIED cubic coefficient depends on I with derivative 2*v*k')

# The manuscript defines a squared stop-loss kernel. It is not odd about q/2.
y = sp.symbols('y', real=True)
half = sp.Rational(1,2)
mid = sp.Rational(1,4)
g_mid = (half*sp.integrate((y-mid)**2,(y,mid,1))
         -half*mid**2-half*sp.integrate((mid-y)**2,(y,0,mid)))/2
assert g_mid == sp.Rational(7,384)
print('DISPROVED stated squared-kernel antisymmetry: g(q/2) =', g_mid)

# Both shifted arguments are nonnegative, so equal first two moments give equality.
from exact_phase_certificates import exact_F
delta = exact_F(half,sp.Integer(1),sp.Integer(1),sp.Integer(1)) - exact_F(
    half,sp.Integer(1),sp.Integer(-1),sp.Rational(3,2))
assert delta == 0
print('DISPROVED unrestricted strict sign dominance: alpha=beta=b=1, S=1/2, delta=0')
poly = 144*S**6-360*S**5+129*S**4-12*S**3-26*S**2-4*S+1
assert sp.Poly(poly,S).count_roots(0,1) == 1
print('VERIFIED reported tricritical polynomial has one root in (0,1); this alone does not certify global criticality')
print('Environment:', platform.python_version(), 'SymPy', sp.__version__)
