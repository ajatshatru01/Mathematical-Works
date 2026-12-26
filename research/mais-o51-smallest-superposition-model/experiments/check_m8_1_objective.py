"""M8.1 exact rational spot checks of the original loss. No global solver."""
import hashlib
import json
import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

import sympy

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algebraic"))
from unified_loss import exact_loss_all_regimes


def average(S, f, knots):
    """Integrate against the atom and uniform law. Each piece is at most cubic."""
    edges = sorted({Q(0), Q(1), *(k for k in knots if 0 < k < 1)})
    integral = sum((r-l) * (f(l) + 4*f((l+r)/2) + f(r)) / 6
                   for l, r in zip(edges, edges[1:]))
    return S*f(Q(0)) + (1-S)*integral


def residual(S, w, other, bias):
    # x is the target. For fixed y the ReLU has at most one knot in x.
    def conditional(y):
        def square(x):
            return (x - max(0, w*(w*x + other*y) + bias))**2
        roots = [-(w*other*y + bias)/(w*w)] if w else []
        return average(S, square, roots)
    # Its knot reaches either endpoint of [0,1] at these y values.
    cuts = [-(bias + w*w*x)/(w*other) for x in (0, 1)] if w*other else []
    return average(S, conditional, cuts)


def original(S, I, penalty, w, u, b, d):
    return (residual(S, w, u, b) + I*residual(S, u, w, d)
            + 2*penalty*w*w*u*u)


@cache
def scalar(S, signal, cross, bias):
    return Q(exact_loss_all_regimes(S, signal, cross, bias))


def chart(S, I, penalty, w, u, b, d):
    a, t = w*w, abs(w*u)
    c = t*t/a if t else u*u
    z = -t if w*u < 0 else t
    return scalar(S, a, z, b) + I*scalar(S, c, z, d) + 2*penalty*t*t


def equal(actual, expected):
    if actual != expected:
        raise ValueError(f"{actual} != {expected}")


def main():
    S, I, penalty = Q(1, 3), Q(5, 3), Q(2, 7)
    point = (Q(1), Q(-2), Q(1, 2), Q(1, 3))
    value = original(S, I, penalty, *point)
    for error, wrong in [
        ("missing penalty factor", chart(S, I, penalty/2, *point)),
        ("omitted atom", chart(Q(0), I, penalty, *point)),
        ("unscaled swap", I*chart(S, 1/I, penalty, point[1], point[0], point[3], point[2])),
    ]:
        try:
            equal(value, wrong)
        except ValueError:
            continue
        raise RuntimeError(f"Accepted {error}")
    equal(value, Q(7708325, 1469664))
    receipt = json.loads((ROOT / "certificates/completeness-model-correspondence-v1.json")
                         .read_text(encoding="utf8"))
    for name, digest in receipt["source_hashes"].items():
        equal(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
    equal(receipt["counts"], dict(scalar_identities=12, interface_jets=8,
                                  stationary_systems=72))
    equal(receipt["false_identity_rejected"], True)

    cases = [point]
    for w, u in ((1, 2), (2, 1), (1, -2), (2, -1), (1, -1)):
        cases.extend((Q(w), Q(u), Q(j, 2), Q(-j, 2)) for j in range(-13, 14))
    cases.extend(tuple(map(Q, row)) for row in [
        (1, 0, 0, Q(1, 3)), (0, 1, Q(1, 3), 0), (0, 0, 0, 0),
        (0, 0, Q(1, 3), Q(1, 3)), (1, 0, 0, -1), (0, 2, 1, -1)])
    codes, seams = set(), set()
    for w, u, b, d in cases:
        loss = original(S, I, penalty, w, u, b, d)
        equal(chart(S, I, penalty, w, u, b, d), loss)
        equal(chart(S, I, penalty, -w, -u, b, d), loss)
        equal(I*chart(S, 1/I, penalty/I, u, w, d, b), loss)
        if w*u:
            corners = (b, b+w*w, b+w*u, b+w*w+w*u)
            sign = 1 if w*u > 0 else -1
            if 0 in corners:
                seams.update((sign, k) for k, x in enumerate(corners) if x == 0)
            else:
                codes.add((sign, ''.join('+' if x > 0 else '-' for x in corners)))
    equal((len(codes), len(seams)), (12, 8))
    half = Q(1, 2)
    for bias, expected in [(Q(0), Q(1, 6)), (Q(-1), Q(1, 6)), (Q(1, 4), Q(5, 48))]:
        equal(original(half, Q(1), Q(1), Q(1), Q(0), Q(0), bias), expected)
    print(f"Python {sys.version.split()[0]}, SymPy {sympy.__version__}")
    print(f"{len(cases)} cases, {len(codes)} strict scalar codes, {len(seams)} signed corners")
    print(f"Reference loss {value}. Three mutations rejected. Axis and symmetry checks passed.")


if __name__ == "__main__":
    main()
