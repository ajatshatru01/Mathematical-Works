"""Exact double-corner test, using the active triangles of the original input law."""
import sympy as sp

from algebraic_candidates import chamber_F


def equal(lhs, rhs):
    if sp.cancel(lhs-rhs) != 0:
        raise ValueError("Incorrect corner identity")


def moments(sign, S, q):
    x, y = sp.symbols("x y")
    # Integrate only the active region. The joint atom has zero first derivative.
    g, low, high = (x+y-1, 1-x, 1) if sign == 1 else (x-y, 0, x)
    def integrate(expr):
        square = q**2*sp.integrate(expr, (y, low, high), (x, 0, 1))
        edge = S*q*sp.integrate(expr.subs(y, 0), (x, 0, 1)) if sign == -1 else 0
        return square+edge
    return tuple(integrate(f) for f in (g, x, g**2, x*g))


def verify():
    S, t = sp.symbols("S t", positive=True)
    b = sp.Symbol("b", real=True)
    q = 1-S
    # Each tuple gives the four compatible scalar extensions at that double zero.
    for sign, codes in ((1, ("---+", "--++", "-+-+", "-+++")),
                        (-1, ("-+--", "-+-+", "++--", "++-+"))):
        G, X, GG, XG = moments(sign, S, q)
        if sign == 1:
            expected = (q**2/6, q**2/3, q**2/12, q**2/8)
            bias, root, residual = -t, 2, q**2/24
        else:
            expected = (S*q/2+q**2/6, S*q/2+q**2/3,
                        S*q/3+q**2/12, S*q/3+q**2/8)
            bias, root = 0, (3*S+2*q)/(3*S+q)
            residual = q**2*(5*S+q)/(24*(3*S+q))
            # Omitting the active target-only edge changes bias stationarity.
            try:
                equal(X/G, 2)
            except ValueError:
                pass
            else:
                raise RuntimeError("Accepted missing edge")
        for found, want in zip((G, X, GG, XG), expected):
            equal(found, want)
        equal(X/G, root)
        equal(root*GG-XG, residual)
        for code in codes:
            F = chamber_F(S, t, sign*t, b, code)
            equal(F.diff(b).subs(b, bias)/2, t*G-X)
            equal(F.subs(b, bias).diff(t)/2, t*GG-XG)
        print(sign, "bias forces", root, "half scale derivative", sp.factor(residual))


if __name__ == "__main__":
    verify()
