"""Exact scalar identities for the unequal-importance participation boundary."""
import sympy as sp

x, y, t, k = sp.symbols("x y t k", positive=True)
half = sp.Rational(1, 2)
critical = (2 + sp.sqrt(2)) / 8

# On a double uniform input, the strong-feature residual of the trial is
# min(X,tY). Integrate conditionally, splitting at tY=1 when t>1.
cut = t * y
inner = sp.integrate(x**2, (x, 0, cut)) + (1 - cut) * cut**2
m_low = sp.integrate(inner, (y, 0, 1))
m_high = sp.integrate(inner, (y, 0, 1/t)) + (1 - 1/t)/3
assert sp.expand(m_low - (t**2/3 - t**3/6)) == 0
assert sp.simplify(m_high - (sp.Rational(1, 3) - 1/(6*t))) == 0

def envelope(moment):
    return sp.cancel(k*(2-t**2)/6 - moment/(2*t**2))

low, high = map(envelope, (m_low, m_high))
opt = 1/(4*k)
value = (2*k-1)/6 + 1/(96*k)
assert sp.factor(low - value + k*(t-opt)**2/6) == 0
assert sp.simplify(value.subs(k, critical)) == 0
assert sp.simplify(opt.subs(k, critical) - (2-sp.sqrt(2))) == 0
assert sp.simplify(low.subs(t, 1) - high.subs(t, 1)) == 0
h = (4*t-3)/(4*t**5)
assert sp.simplify(high.diff(t) - t*(h-k)/3) == 0
assert sp.factor(h.diff(t) - (15-16*t)/(4*t**6)) == 0
assert h.subs(t, 1) == sp.Rational(1, 4) < critical

# Paired samples give a finite-S lower bound, including both interference signs.
cut = 1/sp.sqrt(18)
constant = (sp.integrate(x**2,(x,0,cut)) + (1-cut)*cut**2)/3
assert sp.simplify(constant - (1-sp.sqrt(2)/9)/54) == 0
q = sp.Rational(2, 5)
v = q/3-q*q/4
assert sp.Rational(1, 50) < constant*q*q/v
# Exact witness for positive sparse threshold and a check against extending
# the interior stationary formula into the small-k regime.
assert low.subs({k:half, t:half}) == sp.Rational(1,48)
assert opt.subs(k,sp.Rational(1,16)) > sp.sqrt(2)
print("Both moments, candidate value, critical root, derivative signs and finite-sparsity bound verified.")

def check_continuation():
    from check_intermediate_disappearance import chamber_moment
    a, b, b1, b2, q = sp.symbols("a b b1 b2 q")
    def loss(code, signal, bias):
        moment = chamber_moment(1-q, a, -t, b, code)
        return sp.cancel((q/3 + moment - moment.diff(a)).subs({a:signal, b:bias}))
    strong = loss("++-+", a, b1)
    weak = loss("++--", t*t/a, b2)
    total = strong+k*q*weak
    nuisance = [a,b1,b2]
    origin = {a:1,b1:0,b2:0,q:0}
    equations = sp.Matrix([sp.cancel(total.diff(a)/q),strong.diff(b1),weak.diff(b2)])
    assert equations.subs(origin) == sp.zeros(3,1)
    jac = equations.jacobian(nuisance).subs(origin)
    assert jac == sp.Matrix([[sp.Rational(2,3),1,0],[0,2,0],[0,0,2]])
    velocity = (-jac.inv()*equations.diff(q).subs(origin)).applyfunc(sp.factor)
    assert velocity[1] == 0 and sp.simplify(velocity[2]-(1-t*t)/2)==0
    surplus = k*q*(q/3-q*q/4)-total
    # Stationarity cancels the omitted higher nuisance coefficients through
    # order three. Restrict to the tangent line and take exact coefficients.
    direction = lambda p:p.diff(q)+sum(v*p.diff(u) for v,u in zip(velocity,nuisance))
    for n in range(3):
        coef = sp.factor(surplus.subs(origin)/(2*t*t*sp.factorial(n)))
        assert sp.cancel(coef-(low if n==2 else 0))==0
        surplus=direction(surplus)
    corr=sp.factor(surplus.subs(origin)/(12*t*t))
    k1=sp.radsimp(sp.simplify((-corr/low.diff(k)).subs({k:critical,t:2-sp.sqrt(2)})))
    assert sp.simplify(k1-sp.Rational(11,32)-sp.sqrt(2)/8)==0
    print("quadratic coefficient of the participation cutoff:",sp.expand(k1))
    return k1

if __name__=="__main__":
    check_continuation()
