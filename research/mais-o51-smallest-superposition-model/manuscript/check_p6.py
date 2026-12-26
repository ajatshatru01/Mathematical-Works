"""Check the two printed code tables and the independently transcribed row formulas."""
from pathlib import Path
import re
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "experiments"))
from algebraic_candidates import NEGATIVE_CODES, POSITIVE_CODES, chamber_F


def require(test, where):
    if not test:
        raise ValueError(where)


def tables(paper, supplement):
    codes = re.findall(r"\\signcode\{([+-]{4})\}", paper)
    pairs = re.findall(r"& ([LMR]{2})\b", supplement)
    other = re.findall(r"\\signcode\{([+-]{4})\}", supplement)
    # The appendix also mentions pairs of signs in prose, outside the table.
    require(codes == list(POSITIVE_CODES + NEGATIVE_CODES), "paper codes")
    require(other == codes, "supplement codes")
    bits = {"L": "--", "M": "-+", "R": "++"}
    require(["".join(bits[j] for j in pair) for pair in pairs] == codes, "endpoint order")
    return list(zip(codes, pairs))


def equal(lhs, rhs, where):
    require(sp.cancel(lhs - rhs) == 0, where)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("false claim accepted")


def main():
    paper = (ROOT / "sections/selection.tex").read_text(encoding="utf8")
    app = (ROOT / "appendices/scalar.tex").read_text(encoding="utf8")
    reject(tables, paper.replace(r"\signcode{---+}", r"\signcode{----}", 1), app)
    reject(tables, paper, app.replace("& LM &", "& ML &", 1))
    reject(equal, 1, 0, "false identity")
    cases = tables(paper, app)
    a, z, b, s, S, t = sp.symbols("a z b s S t")
    q = 1-S
    e = 1+s/a
    p = {"L": q*(s+a)/3,
         "M": q*a*(e/3-a*e**3/3+a*(a+1)*e**4/12)}
    p["R"] = p["M"].subs(s, 0)+q*(1-a)**2*s/3-q*(1-a)*s**2/2+s**3/3
    for code, (i, j) in cases:
        primitive = S*p[i].diff(s).subs(s, b)+q*(p[j].subs(s, b+z)-p[i].subs(s, b))/z
        d = (b, b+a, b+z, b+a+z)

        def power(k, n):
            return d[k]**n if code[k] == "+" else sp.S.Zero

        moment = (S**2*power(0, 2)
                  + S*q*(power(1, 3)-power(0, 3))/(3*a)
                  + S*q*(power(2, 3)-power(0, 3))/(3*z)
                  + q**2*(power(3, 4)-power(1, 4)-power(2, 4)+power(0, 4))/(12*a*z))
        loss = q/3+moment-moment.diff(a)
        equal(loss, primitive, "primitive "+code)
        equal(loss, chamber_F(S, a, z, b, code), "generator "+code)
        for sign in (-1, 1):
            for signal in (a, t**2/a):
                cleared = sp.cancel(12*a**3*t**5*loss.subs({a: signal, z: sign*t}))
                sp.Poly(cleared, a, t, b, S, domain=sp.ZZ)

    # An active origin gives an independent correction to the moment.
    reject(equal, loss-S**2*b**2, primitive, "missing atom")
    reject(equal, loss.subs(z, -t), loss.subs(z, t), "discarded sign")
    print("12 printed extensions, 24 formula comparisons and 48 polynomial checks passed.")
    print("Five negative controls rejected. SymPy", sp.__version__)


if __name__ == "__main__":
    main()
