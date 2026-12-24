"""Exact Taylor truncation on a rational box for bounded-degree sign tests."""
from flint import fmpq
from intermediate_clipped_family import ctx,to_poly,Q
from bernstein_separation import cover

def lower_table(poly,box,degree):
    variables=ctx.gens()
    subs=[]
    for x,(l,r) in zip(variables,box):
        a,b=(l+r)/2,(r-l)/2
        subs.append(fmpq(int(a.p),int(a.q))+fmpq(int(b.p),int(b.q))*x)
    centered=poly.compose(*subs)
    kept={}
    error=fmpq(0)
    for key,val in centered.to_dict().items():
        if max(key)<=degree:
            kept[key]=val
        else:
            error+=abs(val)
    zero=(0,)*len(box)
    kept[zero]=kept.get(zero,0)-error
    return to_poly(ctx.from_dict(kept))

def disjunction(polys,box,degree=8):
    return cover([lower_table(p,box,degree) for p in polys],
                 [(Q(-1),Q(1)) for _ in box])
