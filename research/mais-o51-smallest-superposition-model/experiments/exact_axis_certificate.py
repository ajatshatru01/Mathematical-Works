"""Exact local certificate for MAIS-O51; run from the repository root."""
import sympy as s


def certificate():
    S, I, lam, t = s.Rational(1, 2), s.Integer(1), s.Rational(1, 100), s.Rational(1, 10)
    q = 1 - S
    mu = q / 2
    v = q / 3 - mu**2
    negative_second = S * mu**2 + q * mu**3 / 3
    positive_third = q * (1 - mu)**4 / 4
    C = q * v + S * negative_second
    delta = t**2 * (C - I*v + 2*lam) - s.Rational(2, 3)*q*t**3*positive_third + I*v*t**4
    assert t*(1-mu) < 1
    assert mu-t*(1-mu)-t**2*mu > 0
    assert delta < 0
    return dict(S=S, I=I, penalty=lam, mean=mu, variance=v,
                w1=s.Integer(1), w2=-t, b1=t*mu,
                b2=mu+t*mu-t**2*mu, objective=I*v+delta,
                best_axis=I*v, difference=delta)


if __name__ == '__main__':
    for key, value in certificate().items():
        print(f'{key}: {value}')
