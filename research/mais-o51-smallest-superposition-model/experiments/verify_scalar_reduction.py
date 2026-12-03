"""Exact checks for the scalar residual, global penalty bound, and sparse witness.

No stochastic search, floating-point tolerance, or external solver is used.
The universal analytic argument is in results/scalar-reduction-theorems.md.
"""
import platform
import sympy as sp

a, s, S = sp.symbols('a s S', real=True)
x = sp.symbols('x', real=True)
q = 1-S
mu = q/2
v = q/3-q**2/4
h_middle = sp.integrate(((a-1)*x+s), (x,-s/a,1))*q
h_factored = q*(a+s)*((a-1)*a+(a+1)*s)/(2*a**2)
assert sp.factor(h_middle-h_factored) == 0
H_middle = q*(sp.integrate(x**2,(x,0,-s/a))+
              sp.integrate(((a-1)*x+s)**2,(x,-s/a,1)))
H_right = ((1-a)**2)*v+(s-(1-a)*mu)**2
assert sp.simplify(sp.diff(H_middle,s)-2*h_factored) == 0
assert sp.simplify(H_middle.subs(s,0)-H_right.subs(s,0)) == 0
assert sp.simplify(H_middle.subs(s,-a)-q/3) == 0
assert sp.simplify(H_middle.subs(s,-a*(a-1)/(a+1))-
                   q*(a-1)**2/(3*(a+1)**2)) == 0
print('VERIFIED exact scalar residual, endpoint matching, and scalar optimum for a>1')

c, J = sp.symbols('c J', real=True)
gap=(1-a)**2+J*(1-c)**2+2*J*a*c-J
assert sp.expand(gap-(1-a-J*c)**2-J*(1-J)*c**2) == 0
print('VERIFIED global threshold lower-bound square decomposition for 0<J<=1')

qq, d = sp.symbols('q d', positive=True)
# a=1, c=d, b1=b2=0, z=-sqrt(d), 0<d<=1.
# Both predictions lie in [0,target], so the double-continuous contribution
# is at most (1+J)/3. Subtract the explicit axis value.
v_q=qq/3-qq**2/4
E_upper=qq*(1-qq)*J*(1-d)**2/3+qq**2*(1+J)/3
ratio=sp.expand((J*v_q-E_upper)/(2*d))
expected=qq*J/3-qq*J*d/6+qq**2*(J*(1-d)**2/3-(1+J)/3-J/4)/(2*d)
assert sp.expand(ratio-expected) == 0
# d=sqrt(q): an explicit lower bound on lambda_c/q, with error O(sqrt(q)).
t=sp.symbols('t',positive=True)
rate=sp.expand((ratio/qq).subs({qq:t**2,d:t}))
assert sp.simplify(sp.limit(rate,t,0,dir='+')-J/3) == 0
print('VERIFIED explicit sparse-limit lower bound:',sp.factor(rate))
print('VERIFIED sparse upper bound limit:',sp.limit(J*(qq/3-qq**2/4)/qq,qq,0,dir='+'))

# Correct first-stop-loss kernel, including orientation and moment cancellation.
t=sp.symbols('t',real=True)
Kleft=S*(q-t)+q*(q-t)**2/2-(q/2-t)
Kmid=S*(q-t)+q*(q-t)**2/2-q*(1-t)**2/2
Kright=-q*(1-t)**2/2
assert sp.expand(Kleft-q*(t+S)**2/2)==0
assert sp.expand(Kmid-S**2*(q-2*t)/2)==0
assert sp.expand(Kleft+Kright.subs(t,q-t))==0
assert sp.expand(Kmid+Kmid.subs(t,q-t))==0
assert sp.simplify(sp.integrate(Kleft,(t,-S,0))+sp.integrate(Kmid,(t,0,q))+sp.integrate(Kright,(t,q,1)))==0
print('VERIFIED corrected Peano kernel pieces, reflection antisymmetry, and zero integral')
print('Environment:',platform.python_version(),'SymPy',sp.__version__)
