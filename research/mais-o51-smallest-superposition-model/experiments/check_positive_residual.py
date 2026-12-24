"""Exact attempted positive-to-negative comparison on the competitive bias chamber."""
from check_intermediate_disappearance import Q,sp,s,a,b,q,v,chamber_moment,unit
from check_symmetric_threshold_band import cover
from itertools import permutations

x,y=sp.symbols("x y")
axes=(x,y,s)


def poly(expr):
    n,div=sp.fraction(sp.cancel(expr))
    coef,factors=sp.factor_list(div)
    n=n*sp.sign(coef)
    for fac,p in factors:
        if fac not in (x,):
            raise ValueError(f"Unexpected denominator {fac}")
    P=sp.Poly(n,*axes)
    if not P.is_zero:
        for fac in (x,1-x,y,1-y,s,1-s):
            F=sp.Poly(fac,*axes)
            while P.rem(F).is_zero:
                P=P.exquo(F)
    return P


def moments(alpha,z,shift,code):
    M=chamber_moment(s,a,z,b,code)
    C=sp.diff(M,a)/2
    at={a:alpha,b:shift}
    return [sp.cancel(t.subs(at)) for t in (M,C,sp.diff(M,b),sp.diff(C,b))]


def corners(tests,weak):
    # Distances from the triple corner are positive in the open residual cell.
    shifted=[p.shift_list([0 if weak else 1,1,1]).terms() for p in tests]
    count=0
    for order in permutations(range(3)):
        charts=[]
        for terms in shifted:
            terms=[((sum(key),key[order[1]]+key[order[2]],key[order[2]]),
                    c*(-1)**(sum(key)-(key[0] if weak else 0))*Q(1,5)**key[2]) for key,c in terms if c]
            if not terms:
                continue
            low=[min(key[j] for key,c in terms) for j in range(3)]
            charts.append(sp.Poly.from_dict({tuple(i-l for i,l in zip(key,low)):c
                                             for key,c in terms},axes))
        count+=cover(charts,[unit,unit,unit])
    return count


def verify(band=(Q(0),Q(4,5)), coupled=False):
    shift=-x*y
    for alpha,beta in [(1,x),(x,1)]:
        A,B,div,num=moments(alpha,beta,shift,"-+++")
        num=2*num
        # Bias stationarity gives the physical scale r=num/div>0.
        barrier=poly(q**2*div**2/4-2*num*div*B+num**2*A)
        mid=poly((shift+beta*q/2)*(num*alpha+div)+num*alpha**2)
        minus=shift+beta*q
        for code in ("-+-+","-+--","++-+","++--"):
            Am,Bm,_,_=moments(alpha,-beta,minus,code)
            gain=poly(num*(A-Am)-2*div*(B-Bm))
            tests=[barrier,mid,gain]
            if coupled:
                A0,B0,_,_=moments(alpha,-beta,0,"++-+" if alpha==1 else "++--")
                tests.append(poly(num*(A-A0)-2*div*(B-B0)))
                if beta==1:
                    # If the other signal r/x>=9, monotone predictions give
                    # weak loss >=Sq/6 and the other scalar loss >=0.64q/3.
                    tests.extend([poly(num-9*x*div),poly(q*(1-18*x)/4-6*x*x)])
                k=beta/alpha
                length=1 if alpha==1 else x
                ambiguity=sp.cancel(s*k*length**3/(3*(1+k)))
                floor=sp.cancel(s*(-shift/alpha)**3/3+ambiguity-v/q)
                tests.append(poly(sp.cancel((1+x)*floor)))
                diff=q**2*div**2/4-2*num*div*B+num**2*A
                other=beta**2*num
                base=alpha*div
                tests.append(poly(diff*(base+other)**2+v*div**2*(base-other)**2))
            for z,sign in [(minus,code[0]),(minus+alpha-beta,code[3])]:
                tests.append(poly(-z if sign=="+" else z))
            if coupled and beta==1 and code=="++--":
                # Only the Peano-failing, nonnegative translated bias region
                # remains there, so xy<=q<2xy. Substitute q=xy(1+s).
                chart=[poly(p.as_expr().subs(s,1-x*y*(1+s))) for p in tests]
                chart.append(poly(x*y*(1+s)-Q(1,5)))
                count=cover(chart,[unit,unit,unit])
            elif coupled and beta==1:
                count=corners(tests,True)
            else:
                count=cover(tests,[unit,unit,band])
            print(alpha,beta,code,count,flush=True)


if __name__=="__main__":
    verify()
    verify((Q(4,5),Q(1)),coupled=True)
