"""Exact checks for the T38 correction and the equal-importance trial."""
import sys

import sympy as sp

from algebraic_candidates import chamber_F


def equal(left, right):
    residual = sp.cancel(left - right)
    if residual != 0:
        raise ValueError(f"Identity failed, residual = {residual}")


def main():
    q, x, y, z, a, u, w = sp.symbols("q x y z a u w")
    v = q/3 - q**2/4
    alpha, beta = y+z, x+z
    value = chamber_F(1-q, alpha, beta, -x-y-z, "---+")
    lhs = 12*alpha**2*beta*(value-v)/q
    P = (3*x*(y+z)**2 + 3*y**2*z + y*z**2*((z-2)**2+2)
         + z**3*((z-sp.Rational(3, 2))**2+sp.Rational(3, 4)))
    point = {q: sp.S.Half, x: 1, y: 1, z: 1}
    try:
        equal(lhs.subs(point), P.subs(point))
    except ValueError:
        pass
    else:
        raise RuntimeError("Accepted the printed T38 equality")
    equal(lhs.subs(point), sp.Rational(19, 2))
    equal(P.subs(point), 19)
    equal(lhs, q*P)
    equal(chamber_F(1-q, a, u+a, -2*a-u-w, "----") - v, q**2/4)
    value = chamber_F(1-q, a, u+a+w, -a-w, "--++")
    Q = a**3 + (4*u-3)*a**2 + (6*u**2-8*u+3)*a + 3*u-6*u**2
    equal(12*(u+a+w)*(value-v)/q, 3*q*w + 4*u**3 + q*Q)
    equal(Q.diff(a), 3*(a+(4*u-3)/3)**2 + 2*u**2/3)
    equal(4*u**3 + q*Q.subs(a, 0), u*(4*(u-3*q/4)**2 + 3*q*(1-3*q/4)))

    # Weights (1,-1)/sqrt(2), biases q/2. The corner code is ++-+.
    half = sp.S.Half
    edge_gain = 2*(1-q)*q*sp.integrate(((y-q)/2)**2, (y, q, 1))
    equal(edge_gain, q*(1-q)**4/6)
    unclipped = 2*chamber_F(1-q, half, -half, q/2, "++++")
    clipped = 2*chamber_F(1-q, half, -half, q/2, "++-+")
    equal(unclipped, v)
    s = sp.Symbol("S")
    gain = sp.factor((v-clipped-edge_gain).subs(q, 1-s))
    d = sp.Symbol("d")
    triangle = sp.integrate(x*d + d**2/4, (d, 0, s-x), (x, 0, s))
    equal(gain, 2*(1-s)**2*triangle)
    equal(gain, (1-s)**2*s**4/8)
    print(f"Python {sys.version.split()[0]}, SymPy {sp.__version__}")
    print("T38 printed equality rejected (19/2 vs 19). Three barrier identities passed.")
    print("Additional gain beyond the two edge events:", gain)


if __name__ == "__main__":
    main()
