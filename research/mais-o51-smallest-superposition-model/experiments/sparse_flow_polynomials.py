"""Write centered rational polynomial enclosures for the sparse flow checker."""
from fractions import Fraction
from functools import lru_cache
from math import nextafter, inf
from sparse_tail_penalty import (data, system, P, d, fraction, penalty, split_endpoint,
                                X,Y,Z,q,H,half)
def endpoint_series(pair,upper,count):
    terms=[]
    for i in range(count):
        v,pair=split_endpoint(*pair,upper)
        terms.append(v)
    return terms,pair

@lru_cache(maxsize=2)
def polynomials(upper):
    e,k,*_=data(upper)
    _,_,_,n,b,_=system()
    scale=fraction(P(d)*n,b,upper)
    ts,tf=endpoint_series(scale,upper,2 if upper else 1)
    ms,mf=endpoint_series(penalty(upper),upper,2)
    if upper:
        assert ts[0][0]*2==ts[0][1]
        assert ts[1][0]*32==ts[1][1]*15*q
        assert not ms[0][0] and ms[1][0]*24==-25*ms[1][1]
    else:
        assert not ts[0][0] and ms[0][0]*48==-q*q*ms[0][1]
        assert ms[1][0]*384==(-288+32*q-3*q**4)*ms[1][1]
    return [e,k,e.derivative(1),e.derivative(2),k.derivative(1),k.derivative(2),*tf,*mf]

def write_data(path):
    with open(path,"w",encoding="ascii") as out:
        for upper,center in [(False,0)]+[(True,1-(2*i+1)*half/8) for i in range(6)]:
            for poly in polynomials(upper):
                terms=poly.compose(X+center,Y+half,Z+half,q,H).to_dict()
                print(len(terms),file=out)
                for (i,j,k,l,h),v in terms.items():
                    assert h==0
                    frac=Fraction(int(v.p),int(v.q))
                    f=float(frac)
                    lo=nextafter(f,-inf) if f>frac else f
                    hi=nextafter(f, inf) if f<frac else f
                    print(i,j,k,l,lo.hex(),hi.hex(),file=out)
if __name__=="__main__":
    import sys
    write_data(sys.argv[1])
