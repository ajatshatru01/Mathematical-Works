"""Global continuous-disappearance certificate between the cubic zero and one half."""
from check_equal_importance_restricted_crossing import Q,sp,s,h,a,q,v,local,chamber_moment
from integer_bernstein_cover import positive_cover

d,f,g,b=sp.symbols("d f g b")
P=144*s**6-360*s**5+129*s**4-12*s**3-26*s**2-4*s+1
# The extension below the cubic zero is used only for strict polynomial bounds.
knots=[(Q(13355,100000),Q(36702,100000)),(Q(2,10),Q(30278,100000)),
       (Q(3,10),Q(21313,100000)),(Q(4,10),Q(13781,100000)),
       (Q(1,2),Q(8114,100000))]
unit=(Q(0),Q(1))
large=(Q(1,100),Q(1))


def pieces(sign,signal,coordinate):
    corners=(0,signal,sign*d,signal+sign*d)
    cuts=sorted((-sp.sympify(x) for x in corners),key=lambda x:x.subs(d,Q(1,2)))
    result=[]
    for left,right in zip(cuts,cuts[1:]):
        mid=(left+right)/2
        code="".join("+" if (mid+x).subs(d,Q(1,2))>0 else "-" for x in corners)
        M=chamber_moment(s,a,sign*d,b,code)
        vals={a:signal,b:left+(right-left)*coordinate}
        result.append((code,sp.cancel(M.subs(vals)),sp.cancel(sp.diff(M,a).subs(vals)/2)))
    result.append(("++++",v*(signal**2+d**2),v*signal))
    return result


def segments():
    for (lo,h0),(hi,h1) in zip(knots,knots[1:]):
        yield (lo,hi),local.subs(h,h0+(h1-h0)*(s-lo)/(hi-lo))


def large_cover():
    for sign in (-1,1):
        for ca,A,B in pieces(sign,1,f):
            for cb,C,D in pieces(sign,d*d,g):
                if ca==cb=="++++" or (sign==-1 and ca=="++-+" and cb=="++++"):
                    continue
                K=2*q/3-v+(int(ca=="++++")+int(cb=="++++"))*(v-q/3)
                core=sp.Poly(K*(A+C)-(B+D)**2,d,f,g,s)
                leaves=0
                for band,low in segments():
                    gap=core+sp.Poly(K*2*low*d*d,d,f,g,s)
                    leaves+=positive_cover([gap],[large,unit,unit,band])
                print(sign,ca,cb,leaves,flush=True)




def tail_cover():
    for sign,code,start,end in [(-1,"-+-+",-8,0),(-1,"++-+",0,1),(-1,"++++",1,5),
                                (1,"-+-+",-8,-1),(1,"-+++",-1,0),(1,"++++",0,5)]:
        M=chamber_moment(s,a,sign*d,b,code)
        A=M.subs({a:1,b:d*h})
        B=sp.diff(M,a).subs({a:1,b:d*h})/2
        core=sp.Poly(sp.cancel((q/3*(A+v*(d**4+d*d))-(B+v*d*d)**2)/d**2),d,h,s)
        change=sp.Poly(sp.cancel((core.as_expr()-core.as_expr().subs(d,0))/d),d,h,s)
        special=(sign==-1 and code=="++-+")
        limit=Q(1) if special else Q(1,100)
        leaves=0
        for band,low in segments():
            gap=core+sp.Poly(2*q*low/3,d,h,s)
            cuts=[band[0],Q(15,100),band[1]] if special and band[0]==knots[0][0] else list(band)
            for sa,sb in zip(cuts,cuts[1:]):
                if not special or sa>=Q(15,100):
                    leaves+=positive_cover([gap,change],[(Q(0),limit),(Q(start),Q(end)),(sa,sb)])
                    continue
                dl=Q(1,20)
                hl,hr=Q(32,100),Q(41,100)
                for seg in [(Q(0),hl),(hr,Q(1))]:
                    leaves+=positive_cover([gap,change],[(Q(0),dl),seg,(sa,sb)])
                leaves+=positive_cover([gap,change],[(dl,limit),unit,(sa,sb)])
                # On the final box use positive Hessian and the exact minimum at d=0.
                box=[(Q(0),dl),(hl,hr),(sa,sb)]
                dd=core.diff(d).diff(d)
                hh=core.diff(h).diff(h)
                dh=core.diff(d).diff(h)
                for p in [dd,dd*hh-dh**2,
                          sp.Poly(sp.diff(local,h).subs(h,hl),d,h,s),
                          sp.Poly(-sp.diff(local,h).subs(h,hr),d,h,s)]:
                    leaves+=positive_cover([p],box)
        print("tail",sign,code,leaves,flush=True)

def verify():
    from rational_bernstein import coefficients as reference
    from integer_bernstein_cover import coefficients, halves
    from itertools import product
    from math import comb
    from fractions import Fraction
    band=(knots[0][0],knots[-1][0])
    # Independently check all coefficient ratios, including children of a split.
    test=sp.Poly((d-2*f+3*s)**4-d*f*s/7,d,f,s)
    box=[large,unit,band]
    vals=coefficients(test,box)
    children=halves(vals,2)
    midpoint=sum(band)/2
    for array,Sbox in [(vals,band),(children[0],(band[0],midpoint)),(children[1],(midpoint,band[1]))]:
        _,expected=reference(test,box[:2]+[Sbox])
        scale=Fraction(int(array[0,0,0]),1)/expected[(0,0,0)]
        if scale<=0 or any(array[key]!=scale*value for key,value in expected.items()):
            raise ValueError("Coefficient identity")
    K=8*v/3
    for margin in (Q(64,100)-(1-3*q/4),v/16-2*v*Q(9,10000),
                   q/243-2*v*Q(9,10000),q/2-Q(54,1000),
                   16*v-K,256*q/243-K,25*s**2-K,
                   s*q/24-K/80**2,25*s*q-2*K):
        positive_cover([sp.Poly(margin,s)],[band])
    if sp.Poly(P,s).count_roots(knots[0][0],Q(134,1000))!=1:
        raise ValueError("Cubic-zero bracket")
    M=chamber_moment(s,a,-d,b,"++-+")
    A=M.subs({a:1,b:d*h})
    B=sp.diff(M,a).subs({a:1,b:d*h})/2
    optim=sp.cancel((q/3*(A+v*(d**4+d*d)+2*local*d*d)-(B+v*d*d)**2)/d**2)
    cubic=2*v*3*(q-2*h)/4-q*q*(1-h)**4/6
    if optim.subs(d,0)!=0 and sp.factor(optim.subs(d,0))!=0:
        raise ValueError("Axis coefficient identity")
    if sp.factor(sp.diff(optim,d).subs(d,0)-q*cubic/3)!=0:
        raise ValueError("Cubic coefficient identity")
    # At s=1/10 the exact cubic is negative on a bracket of the optimal slope.
    sx=Q(1,10)
    lo,hi=Q(399,1000),Q(401,1000)
    slope=sp.diff(local,h).subs(s,sx)
    if not slope.subs(h,lo)>0>slope.subs(h,hi):
        raise ValueError("Negative control slope")
    positive_cover([sp.Poly(-cubic.subs(s,sx),h)],[(lo,hi)])
    large_cover()
    tail_cover()


if __name__=="__main__":
    verify()
