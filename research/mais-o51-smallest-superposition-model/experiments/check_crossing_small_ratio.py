"""Certify the missing small-weight-ratio end at the optimized local threshold."""
from check_crossing_chamber import (Q, sp, s, h, a, q, v, local, chamber_moment,
                                    unit_coefficients, bisect)


def verify():
    d,b,x,y,z=sp.symbols("d b x y z")
    left=Q(1,2)
    width=Q(17,10000)
    low=local.subs(h,Q(81,1000))
    for sign,code,lo,hi in [(-1,"-+-+",-5,0),(-1,"++-+",0,1),(-1,"++++",1,2),
                           (1,"-+-+",-5,-1),(1,"-+++",-1,0),(1,"++++",0,2)]:
        M=chamber_moment(s,a,sign*d,b,code)
        vals={a:1,b:d*h}
        A=sp.cancel(M.subs(vals))
        B=sp.cancel(sp.diff(M,a).subs(vals)/2)
        gap=sp.cancel((q/3*(A+v*(d**4+d*d)+2*low*d*d)-(B+v*d*d)**2)/d**2)
        change=sp.cancel((gap-gap.subs(d,0))/d)
        box={d:x/100,h:lo+(hi-lo)*y,s:left+width*z}
        def table(expr):
            return unit_coefficients(sp.Poly(expr.subs(box),x,y,z))
        deg,base=table(gap)
        cd,extra=table(change)
        def visit(base,extra,depth):
            if min(base.values())>0 or min(extra.values())>0:
                return 1
            if depth>=26:
                raise ValueError("Small ratio gap unresolved")
            axis=depth%3
            return sum(visit(l,r,depth+1) for l,r in
                       zip(bisect(deg,base,axis),bisect(cd,extra,axis)))
        print(sign,code,visit(base,extra,0),flush=True)


if __name__=="__main__":
    verify()
