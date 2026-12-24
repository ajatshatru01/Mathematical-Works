"""Exact asymmetric chamber exclusion by eliminating the overall weight scale."""
from fractions import Fraction
from itertools import product
from math import comb

from check_equal_importance_restricted_crossing import (
    Q, sp, s, h, a, q, v, local, chamber_moment, bisect, threshold
)


def unit_coefficients(poly):
    degrees=tuple(map(int,poly.degree_list()))
    values={key:Fraction(val) for key,val in poly.terms()}
    indices=list(product(*(range(n+1) for n in degrees)))
    for axis,n in enumerate(degrees):
        after={}
        weights=[[Fraction(comb(k,i),comb(n,i)) for i in range(k+1)] for k in range(n+1)]
        for key in indices:
            after[key]=sum(weight*values.get(key[:axis]+(i,)+key[axis+1:],0)
                           for i,weight in enumerate(weights[key[axis]]))
        values=after
    return degrees,values


def table(gap,d,f,g):
    y=sp.Symbol("y")
    # Represent s through the unit interval. Coefficient arrays retain rational arithmetic.
    poly=sp.Poly(gap,d,f,g,s)
    # Substitution below restricts d to [1/100,1].
    dscale=sp.Poly(Q(1,100)+Q(99,100)*d,d)
    ds=[(dscale**i).terms() for i in range(poly.degree(d)+1)]
    sparsity=sp.Poly(Q(1,2)+Q(17,10000)*y,y)
    terms={}
    powers=[(sparsity**i).terms() for i in range(poly.degree(s)+1)]
    for (i,j,k,l),val in poly.terms():
        for (m,),scale in powers[l]:
            for (di,),weight in ds[i]:
                key=(di,j,k,m)
                terms[key]=terms.get(key,0)+val*scale*weight
    return unit_coefficients(sp.Poly.from_dict(terms,(d,f,g,y)))


def verify_gap(gap,d,f,g,alternative=None):
    degrees,values=table(gap,d,f,g)
    other,extra=table(alternative,d,f,g) if alternative is not None else (None,None)
    def visit(values,extra,box,depth):
        if min(values.values())>0 or extra is not None and min(extra.values())>0:
            return 1
        if extra is not None:
            (dl,dr),(fl,fr),(gl,gr)=box
            # In ++-+ the biases divided by t are f and 1-d+d*g.
            if (dl>=Q(98,100) and fl>=Q(26,100) and fr<=Q(32,100)
                    and 1-dr*(1-gl)>=Q(26,100) and 1-dl*(1-gr)<=Q(32,100)):
                return 1
        if depth>=48:
            raise ValueError("Unresolved asymmetric chamber box")
        axis=depth%3
        lo,hi=box[axis]; mid=(lo+hi)/2
        kids=bisect(degrees,values,axis)
        alts=bisect(other,extra,axis) if extra is not None else (None,None)
        return sum(visit(child,alt,box[:axis]+(sub,)+box[axis+1:],depth+1)
                   for child,alt,sub in zip(kids,alts,((lo,mid),(mid,hi))))
    return visit(values,extra,((Q(1,100),1),(Q(0),1),(Q(0),1)),0)


def verify():
    d,f,g,b=sp.symbols("d f g b")
    lower=local.subs(h,Q(81,1000))
    for sign in (-1,1):
        def pieces(signal,coordinate):
            corners=(0,signal,sign*d,signal+sign*d)
            cuts=sorted((-sp.sympify(x) for x in corners),
                        key=lambda x:x.subs(d,Q(1,2)))
            output=[]
            for left,right in zip(cuts,cuts[1:]):
                bias=left+(right-left)*coordinate
                mid=(left+right)/2
                code="".join("+" if (mid+x).subs(d,Q(1,2))>0 else "-" for x in corners)
                M=chamber_moment(s,a,sign*d,b,code)
                values={a:signal,b:bias}
                output.append((code,sp.cancel(M.subs(values)),sp.cancel(sp.diff(M,a).subs(values)/2)))
            return output
        strong=pieces(1,f)
        weak=pieces(d*d,g)
        # Relax the fully active strong output by centering its affine residual.
        strong.append(("++++",v*(1+d*d),v))
        weak.append(("++++",v*(d**4+d*d),v*d*d))
        for first,A,B in strong:
            constant=2*q/3 if first!="++++" else v+q/3
            for second,C,D in weak:
                if first==second=="++++":
                    continue
                offset=constant+(v-q/3 if second=="++++" else 0)
                gap=(offset-v)*(A+C+2*lower*d*d)-(B+D)**2
                alt=None
                if sign==-1 and first==second=="++-+":
                    T=threshold(-1,Q(1,2)).subs(h,Q(29,100))
                    alt=sp.cancel((gap+(offset-v)*2*d*d*(T-lower))*(2*q/3-v))
                leaves=verify_gap(gap,d,f,g,alt)
                print(sign,first,second,leaves,flush=True)


if __name__=="__main__":
    verify()



