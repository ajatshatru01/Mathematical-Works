"""Exact bounded subdivision. Pending leaves are retained, never certified away."""
from fractions import Fraction as Q
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
UPPER = Q(91, 1000)

def scalar_min(lo, hi):
    if lo <= 1 <= hi:
        return Q(0)
    if hi < 1:
        return Q(5,48)*(1-hi)**2
    return (lo-1)**2/(6*(lo+1)**2)

def lower(box):
    tl, th, al, ah = box
    return scalar_min(al, ah) + scalar_min(tl*tl/ah, th*th/al) + tl*tl/50

def build(box, depth):
    tl, th, al, ah = box
    if ah < tl:
        return {"leaf": "outside_orientation"}
    bound = lower(box)
    if bound > UPPER:
        return {"leaf": "excluded", "lower": str(bound)}
    if depth == 14:
        return {"leaf": "pending"}
    # Choose the longest relative side of the original rectangle.
    axis = 0 if (th-tl)/Q(415,200) >= (ah-al)/Q(1787,200) else 1
    k = 2*axis
    mid = (box[k]+box[k+1])/2
    left, right = list(box), list(box)
    left[k+1], right[k] = mid, mid
    return {"axis": axis, "cut": str(mid),
            "left": build(tuple(left), depth+1), "right": build(tuple(right), depth+1)}

if __name__ == '__main__':
    box = (Q(13,200), Q(107,50), Q(13,200), Q(9))
    certificate = {"schema": "target-scalar-cover-v1", "params": ["1/2","1","1/100"],
                   "root": list(map(str,box)), "threshold": str(UPPER),
                   "scope": "both signs; arbitrary biases; orientation a>=c by I=1 swap",
                   "tree": build(box,0)}
    path = ROOT/'certificates'/'target-scalar-cover.json'
    path.write_text(json.dumps(certificate,separators=(',',':'))+'\n',encoding='utf-8')
    print(path)
