"""Symbolic cross-checks for the scalar calculations in Section 3 and Appendix A."""
import platform

import sympy as sp


def equal(lhs, rhs, label):
    if sp.factor(lhs - rhs) != 0:
        raise ValueError(label)


def main():
    x, s, q, a, z, b, e, r = sp.symbols("x s q a z b e r", real=True)
    # q in (0,1), a > 0 whenever it occurs in a denominator.
    def avg(g):
        return (1-q)*g.subs(x, 0) + q*sp.integrate(g, (x, 0, 1))

    mu, v = q/2, q/3-q**2/4
    equal(avg(x), mu, "mean")
    equal(avg((x-mu)**2), v, "variance")
    equal(avg((b+z*x-(b+z*mu))**2), z**2*v, "random shift variance")
    dead = avg(x**2)
    equal(dead, q/3, "zero output")
    active = avg(((1-a)*x-s)**2)
    equal(active, v*(1-a)**2+(s-(1-a)*mu)**2, "active branch")
    equal(active.subs(a, 0), v+(s-mu)**2, "constant prediction for s >= 0")
    equal(active.subs(s, (1-a)*mu), v*(1-a)**2, "vertex for a <= 1")
    equal(active.diff(s).subs({s: 0, a: 0}), -2*mu, "right slope at zero signal")
    # Integrate directly in x, independently of the interval-length substitution.
    mid = q*(sp.integrate(x**2, (x, 0, -s/a))
             + sp.integrate(((1-a)*x-s)**2, (x, -s/a, 1)))
    cubic = q*(sp.Rational(1, 3)-a*e**2+a*(a+1)*e**3/3)
    equal(mid, cubic.subs(e, 1+s/a), "active length")
    equal(cubic.diff(e), q*a*e*((a+1)*e-2), "length derivative")
    equal(mid.diff(s), q*(a+s)*(a*(a-1)+(a+1)*s)/a**2, "shift derivative")
    for join, other in ((-a, dead), (0, active)):
        for var in (None, s, a):
            # Take partial derivatives before moving onto the join.
            diff = mid-other
            if var is not None:
                diff = diff.diff(var)
            equal(diff.subs(s, join), 0, f"join {join}, derivative {var}")

    star = 2/(a+1)
    floor = q*(a-1)**2/(3*(a+1)**2)
    equal(a*(star-1), -a*(a-1)/(a+1), "shift for a > 1")
    equal(cubic-floor, q*a*(a+1)*(e-star)**2*(e+star/2)/3, "excess")
    equal(3*v/q, 1-3*q/4, "compactness parameter")
    cap = (1+r)/(1-r)
    equal((cap-1)/(cap+1), r, "inversion for 0 < r < 1")
    equal(floor.subs(a, cap), q*r**2/3, "scalar box endpoint")

    controls = [
        (active-(1-q)*s**2, active, "missing atom"),
        (mid.diff(a).subs(s, 0), 0, "false zero signal derivative at upper join"),
        (cubic.subs(e, star), 0, "false zero minimum above unit signal"),
        (dead, v, "dead output mistaken for best constant"),
    ]
    for lhs, rhs, label in controls:
        try:
            equal(lhs, rhs, label)
        except ValueError:
            continue
        raise RuntimeError(f"False identity accepted: {label}")
    print("Scalar identities and both gradient joins passed. Four false identities rejected.")
    print("Python", platform.python_version(), "SymPy", sp.__version__)


if __name__ == "__main__":
    main()
