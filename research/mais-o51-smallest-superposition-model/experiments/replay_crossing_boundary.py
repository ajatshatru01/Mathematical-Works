"""Reproduce the equal-importance disappearance boundary on [0.5,0.5017]."""
import sympy as sp
from check_crossing_chamber import unit_coefficients, verify as chamber_cover
from rational_bernstein import coefficients
from check_crossing_curvature import verify as curvature
from check_crossing_small_ratio import verify as small_ratio
from check_equal_importance_restricted_crossing import (
    Q, s, q, mu, v, strip, certify, verify as crossing
)


def verify():
    x,y,z=sp.symbols("x y z")
    test=sp.Poly((1+2*x-y+3*z)**4-x*y**2*z/7,x,y,z)
    if unit_coefficients(test)!=coefficients(test,[(0,1)]*3):
        raise ValueError("Independent Bernstein coefficient check failed")
    K=8*v/3
    for margin in (Q(64,100)-(1-3*q/4),v/16-2*v*Q(9,10000),
                   q/243-2*v*Q(9,10000),mu-Q(54,1000),
                   16*v-K,256*q/243-K,4*s**2-K,
                   s*q/24-K/80**2,4*s*q-2*K):
        certify(margin,[strip,(0,1)])
    crossing()
    print("strict curvature leaves",curvature(),flush=True)
    chamber_cover()
    small_ratio()


if __name__=="__main__":
    verify()
