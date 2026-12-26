"""Cross-check the printed family table and integrate two trials exactly."""
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def regimes():
    source = (HERE.parent / "results/milestone-4-complete.md").read_text(encoding="utf8")
    paper = (HERE / "sections/examples.tex").read_text(encoding="utf8")
    table = paper.split(r"\midrule")[2].split(r"\bottomrule")[0]
    rows = [row.split("&") for row in table.replace("$", "").replace(
        r"\mathrm", "").replace(" ", "").replace("\n", "").split(r"\\") if row]
    names = {"2 symmetric": "B", "4 asymmetric": "U", "4 axes": "A", "6 tied": "B+U"}
    expected = []
    for line in source.splitlines():
        if line.startswith(r"| \("):
            interval, *cells = [s.strip() for s in line.strip("|").split("|")]
            row = [interval[2:-2].replace(" ", "")]
            for cell in cells:
                row.append(r"\to".join("+".join(names[item] for item in group.split(" + "))
                                       for group in cell.split(" → ")))
            expected.append(row)
    require(len(rows) == 6 and rows == expected, "Regime or endpoint mismatch")
    intervals = ["0<S<S_0", r"S_0\leS\leS_2", "S_2<S<S_x",
                 r"S_x\leS<S_B", "S=S_B", "S_B<S<1"]
    require([row[0] for row in rows] == intervals, "Gap or overlap at a boundary")
    counts = {"B": 2, "U": 4, "A": 4}
    require([sum(counts[c] for c in row[2].split("+")) for row in rows]
            == [8, 4, 4, 6, 10, 8], "Wrong cutoff counts")
    require([("B" in row[1], "B" in row[2]) for row in rows] ==
            [(False, False)]*2 + [(True, False)] + [(True, True)]*2 + [(True, False)],
            "Literal balance endpoints")


def trials():
    x, y, h, q = sp.symbols("x y h q")
    def moment(power, factor):
        full = factor*((x+h)**power + (x+h)**(power+1)/(power+1))/2
        tail = factor*(x+h-1)**(power+1)/(2*(power+1))
        return (full.subs(x, 0) + sp.integrate(full, (x, 0, 1))
                - sp.integrate(tail, (x, 1-h, 1)))/2

    u = 1200*moment(2, 1) + 12
    v = 2400*moment(1, x)
    p = 25*h**7-300*h**6-525*h**5+1750*h**4+201*h**3+672*h**2+1303*h-270
    require(sp.expand(2*u*v.diff(h)-u.diff(h)*v+100*p) == 0, "Scale elimination")
    require(p.subs(h, sp.Rational(18, 100)) < 0 < p.subs(h, sp.Rational(19, 100)),
            "Root bracket")
    r = sp.Rational(39, 50)
    loss = sp.Rational(1, 3) + (u*r**2-v*r)/600
    require(loss.subs(h, sp.Rational(3, 16)) < sp.Rational(91, 1000), "Trial budget")

    first = sp.integrate(sp.integrate(x*x, (x, 0, y/2)) + (1-y/2)*y*y/4, (y, 0, 1))
    pred = y/4-x/2
    change = sp.integrate(pred**2-2*y*pred, (x, 0, y/2), (y, 0, 1))
    edge = sp.integrate((pred**2-2*y*pred).subs(x, 0), (y, 0, 1))
    second = q/3+q*(1-q)*edge+q**2*change
    gap = q**2*first + q*second + q**2/20 - q*(q/3-q**2/4)
    require(sp.expand(gap-q**2*(47*q/128-sp.Rational(1, 30))) == 0, "Sparse excess")
    require(gap.subs(q, sp.Rational(1, 2**60)) < 0, "Sparse participation")


if __name__ == "__main__":
    regimes()
    trials()
    print("Six printed regimes, endpoint counts, literal ranges and both trials verified.")
