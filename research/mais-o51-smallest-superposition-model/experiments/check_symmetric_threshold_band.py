"""Uniform comparison of the symmetric threshold with unrestricted stationary shapes."""
from check_intermediate_disappearance import (
    d,f,g,b,a,s,h,q,v,sp,Q,pieces,chamber_moment,unit,large,positive_cover)
from check_equal_importance_restricted_crossing import threshold
from integer_bernstein_cover import coefficients,packed,packed_halves
import numpy as np

axis=(d,f,g,s)
den=2*q/3-v
nodes=[(".5017",".2880794094"),(".52",".2703190095"),(".55",".2443628160"),
       (".60",".2076094075"),(".65",".1762687392"),(".70",".1482566187"),
       (".73",".1324785843"),(".75",".1222585257"),(".76",".1172194696"),
       (".76338",".1155255885")]

def witnesses():
    T=threshold(-1,Q(1,2))
    for (lo,h1),(hi,h2) in zip(nodes,nodes[1:]):
        lo,hi,h1,h2=map(Q,(lo,hi,h1,h2))
        H=h1+(h2-h1)*(s-lo)/(hi-lo)
        yield (lo,hi),sp.Poly(sp.cancel(T*den).subs(h,H),s).as_expr()


def cover(tests,box,depth_limit=80):
    arrays=[packed(coefficients(test,box)) for test in tests]
    def visit(arrays,depth,region):
        if any(low.min()>0 for low,high in arrays):
            return 1
        arrays=[pair for pair in arrays if pair[1].max()>0]
        if depth>=depth_limit or not arrays:
            raise ValueError(f"Unresolved box {[(float(l),float(r)) for l,r in region]}")
        scores=[max(np.abs(np.diff(low,axis=j)).max()/max(1,np.abs(low).max())
                    if low.shape[j]>1 else 0 for low,high in arrays) for j in range(len(box))]
        axis=int(np.argmax(scores))
        lo,hi=region[axis]; mid=(lo+hi)/2
        return sum(visit(list(kids),depth+1,region[:axis]+[part]+region[axis+1:])
                   for kids,part in zip(zip(*(packed_halves(t,axis) for t in arrays)),[(lo,mid),(mid,hi)]))
    return visit(arrays,0,list(box))


def divided_shapes():
    A,B=next((A,B) for code,A,B in pieces(-1,1,f) if code=="++-+")
    C,D=next((C,D) for code,C,D in pieces(-1,d*d,g) if code=="++-+")
    N=sp.Poly(sp.cancel(96*(7-3*s)*((B+D)**2/den-A-C)/2),*axis)
    # Q = N/(96*(7-3s)*d^2). The physical biases/t are f and 1-d+d*g.
    D=sp.Poly(d,*axis)
    gradient=[D*N.diff(d)-2*N-sp.Poly(g-1,*axis)*N.diff(g),N.diff(f)-N.diff(g)]
    rows=[]
    for p in gradient:
        face=sp.Poly(p.as_expr().subs(d,1),*axis)
        one=(p-face).exquo(D-1)
        two=face.exquo(sp.Poly(f-g,*axis))
        rows.append((one,two))
    det=rows[0][0]*rows[1][1]-rows[0][1]*rows[1][0]
    return N,det


def symmetric_chamber():
    N,det=divided_shapes()
    print("divided determinant",len(det.terms()),det.degree_list(),flush=True)
    base=[det,-det,N.diff(f),-N.diff(f),N.diff(g),-N.diff(g)]
    for band,Wden in witnesses():
        # 96*(7-3s)/den = 1152/q, cancel before converting to a polynomial.
        W=sp.cancel(96*(7-3*s)*Wden/den)
        gap=sp.Poly(d*d*W,*axis)-N
        print("symmetric",band,cover([gap,*base],[large,unit,unit,band]),flush=True)


def other_chambers():
    panels=list(witnesses())
    for sign in (-1,1):
        for ca,A,B in pieces(sign,1,f):
            for cb,C,D in pieces(sign,d*d,g):
                if ca==cb=="++++" or sign==-1 and ca==cb=="++-+":
                    continue
                K=den+(int(ca=="++++")+int(cb=="++++"))*(v-q/3)
                base=sp.Poly(den*(K*(A+C)-(B+D)**2),*axis)
                total=0
                for band,Wden in panels:
                    G=base+sp.Poly(2*d*d*K*Wden,*axis)
                    total+=cover([G],[large,unit,unit,band])
                print(sign,ca,cb,total,flush=True)


def small_ratio():
    full=(Q(nodes[0][0]),Q(nodes[-1][0]))
    K=8*v/3
    for e in ((Q(24,26))**2-(1-3*q/4),v/16-2*v*Q(".0025"),
              q/243-2*v*Q(".0025"),q/2-Q(".056"),
              16*v-K,256*q/243-K,25*s**2-K,
              s*q/24-K/80**2,25*s*q-2*K):
        positive_cover([sp.Poly(e,s)],[full])
    panels=list(witnesses())
    for sign,code,left,right in [(-1,"-+-+",-8,0),(-1,"++-+",0,1),(-1,"++++",1,5),
                                 (1,"-+-+",-8,-1),(1,"-+++",-1,0),(1,"++++",0,5)]:
        M=chamber_moment(s,a,sign*d,b,code)
        A=M.subs({a:1,b:d*h})
        B=sp.diff(M,a).subs({a:1,b:d*h})/2
        core=sp.Poly(sp.cancel(den*(q/3*(A+v*(d**4+d*d))-(B+v*d*d)**2)/d**2),d,h,s)
        count=0
        for band,Wden in panels:
            gap=core+sp.Poly(2*q*Wden/3,d,h,s)
            count+=cover([gap],[(Q(0),Q(".01")),(Q(left),Q(right)),band])
        print("tail",sign,code,count,flush=True)


if __name__=="__main__":
    small_ratio()
    symmetric_chamber()
    other_chambers()
