"""Shape quotients and unrestricted exclusions near the sparse threshold exchange."""
from check_intermediate_disappearance import Q,sp,s,h,a,q,v,d,f,g,pieces,unit,positive_cover
from check_equal_importance_restricted_crossing import threshold

band=(Q("0.76338"),Q("0.76339"))
den=2*q/3-v


def numerator(expr):
    num,div=sp.fraction(sp.cancel(expr))
    # The sign of every cleared denominator must be certified on the physical box.
    divs=sp.factor_list(div)
    sign=sp.sign(divs[0])
    for factor,power in divs[1]:
        if factor==d or factor==3*q+4:
            continue
        if factor==s-1 or factor==3*s-7:
            sign*=(-1)**power
            continue
        if factor==s or factor==1-s:
            continue
        raise ValueError(f"Unexpected denominator factor {factor}")
    return sign*num


def shape(ca,cb):
    A,B=next((A,B) for code,A,B in pieces(-1,1,f) if code==ca)
    C,D=next((C,D) for code,C,D in pieces(-1,d*d,g) if code==cb)
    return sp.cancel(((B+D)**2/den-A-C)/(2*d*d))


def centers():
    for cb,y0 in [("++-+",[1,.1155,.1155]),("++--",[.8473,.0977,.89])]:
        expr=shape("++-+",cb)
        gr=[sp.diff(expr,z) for z in (d,f,g)]
        for point in band:
            root=sp.nsolve([G.subs(s,point) for G in gr],(d,f,g),y0,prec=42)
            sub={s:point,**dict(zip((d,f,g),root))}
            print(cb,point,[float(z) for z in root],float(expr.subs(sub)),float(sp.diff(expr,s).subs(sub)),flush=True)




from integer_bernstein_cover import coefficients,halves,packed,packed_halves
import numpy as np
from fractions import Fraction
from functools import lru_cache

coords=(d,f,g)
axes=(*coords,s)
centers_by_code={
    "++-+":tuple(map(Q,("1",".115523",".115523"))),
    "++--":tuple(map(Q,(".84725",".097709",".88931")))}
radii={
    "++-+":tuple(map(Q,(".0006",".0002",".0006"))),
    "++--":tuple(map(Q,(".00035",".000075",".002")))}
endpoints={
    "++-+":(("1",".115525588542",".115525588542"),("1",".115520583657",".115520583657")),
    "++--":((".847298187213",".097716435569",".889563722318"),
             (".847201713876",".097700869852",".889062078190"))}


def poly(expr):
    return sp.Poly(expr,*axes)


@lru_cache(None)
def system(code):
    obj=shape("++-+",code)
    der=sp.Matrix([sp.cancel(sp.diff(obj,x)*2*d**3*den) for x in coords])
    if not all(e.is_polynomial(*axes) for e in der):
        # chamber formulas have additional shape denominators; clear them collectively
        div=sp.lcm([sp.fraction(e)[1] for e in der])
        der=der.applyfunc(lambda x:sp.cancel(x*div))
    c=centers_by_code[code]
    jac=der.jacobian(coords).subs(dict(zip(axes,(*c,sum(band)/2))))
    return obj,[poly(e) for e in jac.inv()*der]


def local_box(code):
    return [(x-w,x+w) for x,w in zip(centers_by_code[code],radii[code])]


def root(code,center,radius,Sbox):
    _,original=system(code)
    sub=dict(zip(axes,(*center,sum(Sbox)/2)))
    J=sp.Matrix([[row.diff(x).as_expr().subs(sub) for x in coords] for row in original])
    W=J.inv()
    gradient=[sum((W[i,j]*original[j] for j in range(3)),poly(0)) for i in range(3)]
    box=[(x-w,x+w) for x,w in zip(center,radius)]+[Sbox]
    def ab(poly,domain):
        vals,scale=coefficients(poly,domain,with_scale=True)
        return Q(int(abs(vals).max()),scale)
    for i,row in enumerate(gradient):
        offset=sp.Poly(row.as_expr().subs(dict(zip(coords,center))),s)
        bound=ab(offset,[Sbox])
        for j,x in enumerate(coords):
            deriv=poly(int(i==j))-row.diff(x)
            bound+=radius[j]*ab(deriv,box)
        if bound>=radius[i]:
            raise ValueError(f"{code} contraction row {i}, factor {float(bound/radius[i])}")
    return box


def stationary_branch(code):
    obj,gradient=system(code)
    outer=local_box(code)+[band]
    lo,hi=band
    ends=[tuple(map(Q,row)) for row in endpoints[code]]
    interpolants=[a0+(a1-a0)*(s-lo)/(hi-lo) for a0,a1 in zip(*ends)]
    radius=tuple(map(Q,(".0000005",".0000002",".000002")))
    # All stationary roots in the outer box belong to a much narrower tube.
    slack=[]
    for j,x in enumerate(coords):
        residual=poly(x-interpolants[j])-gradient[j]
        slack.extend([poly(radius[j])+residual,poly(radius[j])-residual])
    arrays=[packed(coefficients(p,outer)) for p in [*gradient,*slack]]
    def localize(tables,depth):
        if all(low.min()>0 for low,high in tables[3:]) or any(
                low.min()>0 or high.max()<0 for low,high in tables[:3]):
            return 1
        if depth>=65:
            raise ValueError("Stationary tube not isolated")
        # Each stationarity equation is a necessary equality; dimensionless
        # variation picks a split without participating in proof acceptance.
        scores=[max(np.abs(np.diff(low,axis=j)).max()/max(1,np.abs(low).max())
                    if low.shape[j]>1 else 0 for low,high in tables[:3]) for j in range(4)]
        axis=int(np.argmax(scores))
        return sum(localize(list(group),depth+1)
                   for group in zip(*(packed_halves(T,axis) for T in tables)))
    print("tube leaves",code,localize(arrays,0),flush=True)
    print("tube",code,flush=True)
    # Uniform contraction at fixed S about a moving center.
    def absolute(p,box):
        vals,scale=coefficients(p,box,with_scale=True)
        return Q(int(abs(vals).max()),scale)
    offsets=[sp.Poly(row.as_expr().subs(dict(zip(coords,interpolants))),s)
             for row in gradient]
    jac=[[poly(int(i==j))-row.diff(x) for j,x in enumerate(coords)] for i,row in enumerate(gradient)]
    tube_panels=[]
    for i in range(16):
        seg=(lo+(hi-lo)*i/16,lo+(hi-lo)*(i+1)/16)
        box=[]
        for line,w in zip(interpolants,radius):
            ends_here=[line.subs(s,t) for t in seg]
            box.append((min(ends_here)-w,max(ends_here)+w))
        box.append(seg)
        tube_panels.append(box)
        for j,row in enumerate(jac):
            bound=absolute(offsets[j],[seg])+sum(w*absolute(term,box) for w,term in zip(radius,row))
            if bound>=radius[j]:
                raise ValueError(f"{code} tube contraction {i},{j}: {float(bound/radius[j])}")
    print("contraction",code,flush=True)
    direction=1 if code=="++--" else -1
    test=poly(numerator(direction*(sp.diff(obj,s)+Q(".0266"))))
    for panel in tube_panels:
        positive_cover([test],panel)
    for j,sx in enumerate(band):
        center=tuple(map(Q,endpoints[code][j]))
        box=root(code,center,(Q("0.00000000001"),)*3,(sx-Q(1,10**15),sx+Q(1,10**15)))
        if not all(l<x<y<r for (x,y),(l,r) in zip(box,outer[:3])):
            raise ValueError("Endpoint box outside uniqueness domain")
        level=[Q(".03914611935"),Q(".039145853")][j]
        direction=1 if (code=="++-+")== (j==0) else -1
        positive_cover([poly(numerator(direction*(obj-level)))],box)
    print("stationary branch",code,flush=True)


def interior_checks():
    for code in centers_by_code:
        stationary_branch(code)


def candidate_cover(G,code,box):
    _,gradient=system(code)
    tables=[coefficients(p,box) for p in [G,*gradient]]
    inner=local_box(code)
    def visit(tables,region,depth):
        if tables[0].min()>0 or any(v.min()>0 or v.max()<0 for v in tables[1:]):
            return 1
        if all(lo<=x and y<=hi for (x,y),(lo,hi) in zip(region,inner)):
            return 1
        if depth>=80:
            raise ValueError(f"Unresolved stationary region {region}")
        # Split the dimension with the largest relative variation of the loss gap.
        scores=[]
        for axis in range(4):
            score=max(float(Fraction(int(abs(np.diff(T,axis=axis)).max()),max(1,int(abs(T).max()))))
                      if T.shape[axis]>1 else 0 for T in tables)
            scores.append(score)
        axis=max(range(4),key=scores.__getitem__)
        children=[halves(T,axis) for T in tables]
        lo,hi=region[axis]; mid=(lo+hi)/2
        return sum(visit(list(group),region[:axis]+[part]+region[axis+1:],depth+1)
                   for group,part in zip(zip(*children),[(lo,mid),(mid,hi)]))
    return visit(tables,box,0)


def global_cover():
    witness=threshold(-1,Q(1,2)).subs(h,Q(".11552"))
    for sign in (-1,1):
        for ca,A,B in pieces(sign,1,f):
            for cb,C,D in pieces(sign,d*d,g):
                if ca==cb=="++++":
                    continue
                K=den+(int(ca=="++++")+int(cb=="++++"))*(v-q/3)
                G=poly(sp.cancel((K*(A+C+2*witness*d*d)-(B+D)**2)*den))
                box=[(Q(1,100),Q(1)),unit,unit,band]
                if sign==-1 and ca=="++-+" and cb in centers_by_code:
                    leaves=candidate_cover(G,cb,box)
                else:
                    leaves=positive_cover([G],box)
                print("global",sign,ca,cb,leaves,flush=True)

def small_ratio():
    witness=threshold(-1,Q(1,2)).subs(h,Q(".11552"))
    # r<25 from B1. For r<=.95, Fstrong>=v*.05^2 and c<=.000095.
    # For r>=1.25, Fstrong>=q/243 and c<=.0025. This forces t<=.0125.
    for expr in ((Q(24,26))**2-(1-3*q/4),
                 v*Q(".05")**2-2*v*Q(".000095"),q/243-2*v*Q(".0025"),
                 q/2-Q(".056"),2*witness+v-2*v/Q(".95")):
        positive_cover([sp.Poly(numerator(expr),s)],[band])
    # Establish symmetry of the first branch: a root of the scalar symmetric
    # bias derivative must lie strictly inside the stationary box.
    T=threshold(-1,Q(1,2))
    for point,sgn in [(Q(".11551"),1),(Q(".11554"),-1)]:
        positive_cover([sp.Poly(numerator(sgn*sp.diff(T,h).subs(h,point)),s)],[band])
    print("small ratio and symmetric stationarity",flush=True)


if __name__=="__main__":
    small_ratio()
    interior_checks()
    global_cover()
