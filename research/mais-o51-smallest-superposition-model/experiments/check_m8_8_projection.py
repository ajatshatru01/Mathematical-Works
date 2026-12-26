"""M8.8. Check projection by independent multiplication maps and exact specializations."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
from unittest.mock import patch
import hashlib
import json
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"solver"))
import sympy as sp
import threshold_cells as cad
from exact_determinant import determinant
from progress_log import stage,emit

REPORT = ROOT/"certificates/milestone-8-8-projection-v1.json"
x,z,v,t = sp.symbols("x z v t")
Q = sp.Rational


def same(left,right):
    if left!=right:
        raise ValueError("Projection comparison failed")


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("Incorrect projection accepted")


def pivots(f,g):
    # Columns of (u,v) -> uf+vg mod the space of terms of degree < j.
    # Construct via multiplying polynomials, reading highest coefficients first.
    if f.degree()<g.degree():
        f,g = g,f
    m,n = f.degree(),g.degree()
    ans = []
    for j in range(n):
        imgs = [p*sp.Poly(t**i,t) for p,limit in [(f,n-j),(g,m-j)] for i in reversed(range(limit))]
        block = sp.Matrix([[p.nth(d) for p in imgs] for d in range(m+n-j-1,j-1,-1)])
        ans.append(sp.expand(block.det(method="berkowitz")))
    return ans


def cuts(expressions):
    return {sp.Poly(p,x,z,v).monic().as_expr() for e in expressions if e.free_symbols
            for p,_ in sp.factor_list(e)[1]}


def prefixes(poly):
    # Try every positive degree that can survive any specialization.
    for d in range(1,poly.degree()+1):
        if poly.nth(d)==0 or any(poly.nth(j).is_number and poly.nth(j)!=0
                                  for j in range(d+1,poly.degree()+1)):
            continue
        yield sp.Poly(sum(poly.nth(j)*t**j for j in range(d+1)),t)


def reference(polys):
    projected,prior = [],[]
    for expr in polys:
        p = sp.Poly(expr,t)
        projected.extend(p.all_coeffs())
        variants = list(prefixes(p))
        actual = list(cad.polynomial_prefixes(expr,t))
        same(actual,[u.all_coeffs() for u in reversed(variants)])
        for u in variants:
            projected.extend(pivots(u,u.diff()))
            for other in prior:
                for r in other:
                    projected.extend(pivots(u,r))
        prior.append(variants)
    return cuts(projected)


def degree_grid():
    # Every pair of multisets on three roots, degrees one to four.
    pool = []
    for d in range(1,5):
        for roots in combinations_with_replacement((-1,0,1),d):
            p = sp.Poly(Q((-1)**d,d+1)*sp.prod(t-r for r in roots),t)
            pool.append((p,Counter(roots)))
    def test(p,r,answer):
        seq = list(cad.gcd_pivots(p.all_coeffs(),r.all_coeffs()))
        first = next((j for j,c in enumerate(seq) if c!=0),min(p.degree(),r.degree()))
        same(first,answer)
    hist = Counter()
    for j,((p,a),(r,b)) in enumerate(combinations_with_replacement(pool,2),1):
        common = sum((a&b).values())
        test(p,r,common)
        hist[common]+=1
        if j%100==0 or j==595:
            emit("multiset-pairs",completed=j,total=595)
    for p,a in pool:
        test(p,p.diff(),p.degree()-len(a))
    same(sum(hist.values()),595)
    return {str(k):hist[k] for k in sorted(hist)}


def symbolic():
    fam = [
        [x*t**4+z*t**2+Q(1,3)*t+v, z*t**3+x*t+v-1, x-z],
        [(t-1)*(t-2)+x,(t-1)*(t-v)+z],
        [(t-1)**2*(t-v)+x*t+z],
        [x*t+z, x*t**2+z*t+v, t**2+1,t**2+2],
        [v*t**3+z*t+x, x*t**2+z*t+Q(2,7), z**2-v]]
    out = []
    for n,polys in enumerate(fam,1):
        expected = reference(polys)
        for mode in ("sympy","flint"):
            with patch.dict(os.environ,MAIS_DETERMINANT_BACKEND=mode,MAIS_RESULTANT_BACKEND=mode):
                actual = cad.project(tuple(polys),t)
                same(cuts(actual),expected)
        reject(same,expected-{sorted(expected,key=str)[0]},expected)
        out.append(dict(input=list(map(str,polys)),cut_count=len(expected)))
        emit("coefficient-family",completed=n,total=len(fam),cuts=len(expected))
    # On x=z=0, the pair shares a root, or the cubic has a repeated root.
    # A zero resultant alone cannot distinguish the extra coincidence at v=2 or v=1.
    for polys,at in [(fam[1],2),(fam[2],1)]:
        p = sp.Poly(polys[0],t)
        r = sp.Poly(polys[1],t) if len(polys)>1 else p.diff()
        seq = list(cad.gcd_pivots(p.all_coeffs(),r.all_coeffs()))
        same(len(seq),2)
        zero,one = [sp.expand(y.subs({x:0,z:0})) for y in seq]
        same(zero,0)
        same(sp.Poly(one,v).sqf_part().monic().as_expr(),v-at)
        same(one.subs(v,at),0)
        same(one.subs(v,at+Q(1,8))!=0,True)
    return out


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Recompute all operations without consulting checkpoints.
    os.environ.update(MAIS_RESULTANT_CACHE="",MAIS_PROJECTION_CACHE="",
                      MAIS_RESULTANT_BACKEND="flint",MAIS_DETERMINANT_BACKEND="flint")
    with stage("pivot-controls"):
        f,g = [sp.Poly(e,t) for e in (t**3-3*t+2,t**2-1)]
        reject(same,list(cad.gcd_pivots(f.all_coeffs(),g.all_coeffs())),[0,0])
        reject(same,list(cad.polynomial_prefixes(x*t**3+z*t+1,t)),[[x,0,z,1]])
        reject(determinant,[[1,2]])
        for rows in ([],[[0,x],[z,1]],[[1,x,0],[2,2*x,0],[1,z,v]],
                     [[0,1,x,2],[0,3,z,x],[v,0,1,0],[Q(3,7),x,2,1]]):
            same(sp.expand(determinant(rows)-sp.Matrix(rows).det(method="berkowitz")),0)
    with stage("all-multiset-pairs"):
        hist = degree_grid()
    with stage("independent-reducta-and-determinants"):
        families = symbolic()
    paths = ["experiments/"+Path(__file__).name]+["solver/"+p+".py" for p in
             ("threshold_cells","exact_resultant","exact_determinant","projection_checkpoint")]
    paths += ["results/milestone-8-3-master-theorem.md","results/algorithmic-coverage-audit.md"]
    return dict(scope="Projection cuts, derivative and pair gcd degrees over rational polynomials",
                pairs_by_gcd_degree=hist,derivative_pairs=34,determinants=4,
                families=families,negative_controls=8,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in paths})


if __name__=="__main__":
    data = run()
    if sys.argv[1:]==["--write-new"]:
        with REPORT.open("x",encoding="utf8",newline="\n") as out:
            json.dump(data,out,indent=2)
            out.write("\n")
    same(data,json.loads(REPORT.read_bytes()))
    print("Verified 595 pairs, 34 derivatives and five symbolic projection families")
