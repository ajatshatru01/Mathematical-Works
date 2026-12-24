"""Stationary equations regular at the sparse equal-weight corner."""
from check_sparse_normalized_ties import X,Y,Z,q,H,ctx,equations,cast,Q,sp
from flint import fmpq
from functools import lru_cache
zero=0*X
def strip(row):
    while row and not divmod(row,1-X)[1]:row=row//(1-X)
    return row
@lru_cache(maxsize=1)
def corner():
    E,K,sc,v,o=[strip(r.compose(X,Y,Z,(1-X)*q,H)) for r in equations()]
    K=strip(K+Z*q*E)
    fy=fmpq(3,8)*(K-q*E/2)
    basis=[fy,fy+E/2,fy+3*sc/4]
    def face(r):return r.compose(1+zero,Y,Z,q,H)
    vars=(Y,Z,H)
    for b,j in zip(basis,vars):assert face(b)==j-fmpq(1,2)
    def reduce(r):
        for i in range(8):
            top=face(r)
            rest=r
            for j,b in zip(vars,basis):
                args=[X,Y,Z,q,H];args[(X,Y,Z,q,H).index(j)]=zero+fmpq(1,2)
                nxt=top.compose(*args)
                coeff,rem=divmod(top-nxt,j-fmpq(1,2));assert not rem
                rest-=coeff*b;top=nxt
            if top:return rest,i,top
            r,rem=divmod(rest,1-X);assert not rem
        raise RuntimeError("corner reduction incomplete")
    return E,K,sc,reduce(v),reduce(o)
if __name__=="__main__":
    *_,v,o=corner()
    for row,i,face in (v,o):
        print(i,face,flush=True)
