"""Generate or check the finite Bernstein witnesses for Appendix B.

The original residual generator supplies the polynomials. Replay uses exact
integers and the saved trees, independently of the packed split heuristic.
"""
import argparse
import json
from math import comb, lcm
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / "experiments"), str(ROOT / "solver")]
from progress_log import emit, stage
import check_positive_residual as residual

WITNESS = HERE / "p7-trees.json"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def table(poly, box):
    """Tensor Bernstein coefficients, scaled by positive integers only."""
    args = poly.gens
    scaled = poly.as_expr().subs(
        {x: lo + (hi-lo)*x for x, (lo, hi) in zip(args, box)})
    unit = sp.Poly(scaled, *args, domain=sp.QQ).clear_denoms(convert=True)[1]
    if unit.is_zero:
        return np.zeros((1,)*len(args), dtype=object)
    shape = tuple(n+1 for n in unit.degree_list())
    arr = np.zeros(shape, dtype=object)
    for idx, value in unit.terms():
        arr[idx] = int(value)
    for axis, size in enumerate(shape):
        n = size-1
        den = lcm(*(comb(n, i) for i in range(size)))
        row = np.moveaxis(arr, axis, 0)
        mat = np.array([[comb(k, i)*(den//comb(n, i)) for i in range(size)]
                        for k in range(size)], dtype=object)
        arr = np.moveaxis((mat @ row.reshape(size, -1)).reshape(row.shape), 0, axis)
    return arr


def split(arr, axis):
    row = np.moveaxis(arr, axis, 0)
    n = len(row)-1
    out = [np.empty_like(row), np.empty_like(row)]
    for j in range(n+1):
        out[0][j] = row[0]*(1 << (n-j))
        out[1][n-j] = row[-1]*(1 << (n-j))
        row = row[1:]+row[:-1]
    return tuple(np.moveaxis(child, 0, axis) for child in out)


def verify(tree, tables):
    if type(tree) is int:
        require(0 <= tree < len(tables), "invalid test index")
        require(tables[tree].min() > 0, "leaf lacks strict positivity")
        return 1
    require(type(tree) is list and len(tree) == 3, "invalid split")
    axis, left, right = tree
    require(type(axis) is int and 0 <= axis < 3, "invalid axis")
    children = [split(t, axis) for t in tables]
    return (verify(left, [pair[0] for pair in children])
            + verify(right, [pair[1] for pair in children]))


def search(tests, box):
    # Only used to propose trees. All leaves are checked again by verify().
    from integer_bernstein_cover import coefficients, packed, packed_halves

    def visit(rows, depth):
        for i, (low, high) in rows:
            if low.min() > 0:
                return i
        rows = [(i, pair) for i, pair in rows if pair[1].max() > 0]
        require(rows and depth < 80, "unresolved region")
        scores = [max(np.abs(np.diff(lo, axis=j)).max()/max(1, np.abs(lo).max())
                      if lo.shape[j] > 1 else 0 for _, (lo, hi) in rows)
                  for j in range(3)]
        axis = int(np.argmax(scores))
        parts = [(i, packed_halves(pair, axis)) for i, pair in rows]
        return [axis] + [visit([(i, kids[k]) for i, kids in parts], depth+1)
                         for k in (0, 1)]

    return visit([(i, packed(coefficients(p, box))) for i, p in enumerate(tests)], 0)


def controls():
    x, y, z = residual.axes
    box = [residual.unit]*3
    one = table(sp.Poly(1, x, y, z), box)
    linear = table(sp.Poly(4*x-1, x, y, z), box)
    require(verify([0, 0, 1], [one, linear]) == 2, "valid split")
    for tree, tables in [(0, [-one]), (0, [0*one]), (1, [one]),
                         ([0, 1, 0], [one, linear]), ([0, 0], [one])]:
        try:
            verify(tree, tables)
        except ValueError:
            continue
        raise RuntimeError("false Bernstein claim accepted")


def run(generate):
    controls()
    records = [] if generate else json.loads(WITNESS.read_text(encoding="utf8"))
    expected = json.loads((ROOT / "certificates/milestone-8-5-reductions-v1.json")
                          .read_text(encoding="utf8"))["bands"]
    cursor = total = 0
    for band, bounds in (("lower", (0, sp.Rational(4, 5))),
                         ("upper", (sp.Rational(4, 5), 1))):
        rows, pending = [], []

        def cover(tests, box):
            nonlocal cursor
            tree = search(tests, box) if generate else records[cursor]["tree"]
            count = verify(tree, [table(p, box) for p in tests])
            pending.append(dict(tree=tree, tests=len(tests), leaves=count))
            cursor += 1
            return count

        def finish(a, z, code, leaves, **kwargs):
            nonlocal total
            ident = [str(a), str(z), code, leaves]
            require(ident == expected[band][len(rows)], "case or leaf count changed")
            want = 6 if band == "upper" and str(a) == "x" and code != "++--" else 1
            require(len(pending) == want, "missing permutation")
            for i, data in enumerate(pending):
                item = dict(band=band, case=ident[:3], chart=i, **data)
                if generate:
                    records.append(item)
                else:
                    require(records[cursor-len(pending)+i] == item, "witness mismatch")
            rows.append(ident)
            pending.clear()
            total += leaves
            emit("verified-case", band=band, completed=len(rows), total=8, case=ident)
            print(band, len(rows), "/8", ident, flush=True)

        with stage("exact-"+band, total=8), patch.object(residual, "cover", cover), \
                patch.object(residual, "print", finish, create=True):
            residual.verify(tuple(map(sp.Rational, bounds)), coupled=band == "upper")
        require(len(rows) == 8 and not pending, "incomplete band")
    require(cursor == len(records) == 31 and total == 177, "incomplete cover")
    if generate:
        with WITNESS.open("x", encoding="utf8") as stream:
            stream.write("[\n"+",\n".join(json.dumps(r) for r in records)+"\n]\n")
    print("Verified 16 cases, 31 trees, 177 strict leaves. Five false claims rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="create a new witness only")
    run(parser.parse_args().generate)
