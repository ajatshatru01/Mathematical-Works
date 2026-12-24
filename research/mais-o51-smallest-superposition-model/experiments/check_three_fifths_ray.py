"""Global symmetric branch at S=3/5 for the whole regularization ray."""
from check_intermediate_disappearance import d,f,g,s,h,a,q,v,sp,Q,pieces,unit,chamber_moment
from integer_bernstein_cover import coefficients,packed,packed_halves,positive_cover
import numpy as np

sx=Q(3,5)
Hbox=(Q(".04"),Q(".21"))
axes=(d,f,g,h)
M=chamber_moment(sx,a,-1,h,"++-+")
A0=M.subs(a,1)
B0=sp.diff(M,a).subs(a,1)/2
scale=sp.cancel(2*sp.diff(B0,h)/sp.diff(A0,h))
lam=sp.cancel(B0/scale-A0)
V=sp.cancel(2*(1-sx)/3-2*scale*B0)


def poly(expr):
    num,den=sp.fraction(sp.cancel(expr))
    if set(den.free_symbols)-{h}:
        raise ValueError("Unexpected denominator")
    if den.subs(h,sum(Hbox)/2)<0:
        num,den=-num,-den
    if not den.is_Integer:
        positive_cover([sp.Poly(den,h)],[Hbox])
    return sp.Poly(num,*axes)


def cover(polys,exception):
    box=[(Q(1,20),Q(1)),unit,unit,Hbox]
    arrays=[packed(coefficients(p,box)) for p in polys]
    def visit(arrays,region,depth):
        if any(low.min()>0 for low,high in arrays):
            return 1
        if exception:
            (dl,dr),(fl,fr),(gl,gr),(hl,hr)=region
            if dl>=Q(".995") and max(fr-hl,hr-fl,gr-hl,hr-gl)<=Q(".005"):
                return 1
        arrays=[pair for pair in arrays if pair[1].max()>0]
        if depth>=72 or not arrays:
            raise ValueError(f"Unresolved parameter box {region}")
        scores=[max(np.abs(np.diff(low,axis=j)).max()/max(1,np.abs(low).max())
                    if low.shape[j]>1 else 0 for low,high in arrays) for j in range(4)]
        axis=int(np.argmax(scores))
        lo,hi=region[axis]; mid=(lo+hi)/2
        return sum(visit(list(kids),region[:axis]+[part]+region[axis+1:],depth+1)
                   for kids,part in zip(zip(*(packed_halves(T,axis) for T in arrays)),[(lo,mid),(mid,hi)]))
    return visit(arrays,box,0)


def setup(ca,cb,A,B,C,D):
    K=(2*q/3+(int(ca=="++++")+int(cb=="++++"))*(v-q/3)).subs(s,sx)
    second=(A+C).subs(s,sx)+2*lam*d*d
    first=(B+D).subs(s,sx)
    return sp.cancel((K-V)*second-first**2),second,first


def global_cover():
    for sign in (-1,1):
        for ca,A,B in pieces(sign,1,f):
            for cb,C,D in pieces(sign,d*d,g):
                if ca==cb=="++++":
                    continue
                gap,second,first=setup(ca,cb,A,B,C,D)
                # Fixed scale optimality gives rd=dB/(A+penalty)>=0.62.
                K=(2*q/3+(int(ca=="++++")+int(cb=="++++"))*(v-q/3)).subs(s,sx)
                checks=[poly(gap),poly(Q(".62")*second-d*first),poly(K-V-24*first),poly(-lam),poly(V-v.subs(s,sx))]
                symmetric=(sign==-1 and ca==cb=="++-+")
                if symmetric:
                    checks=checks[:2]
                    # Multiply by an invertible constant preconditioner. Each
                    # stationary shape satisfies all transformed equations.
                    eq=sp.Matrix([sp.cancel(2*sp.diff(first,x)*second-first*sp.diff(second,x))
                                  for x in (d,f,g)])
                    mid={d:1,f:Q(".14"),g:Q(".14"),h:Q(".14")}
                    jac=eq.jacobian((d,f,g)).subs(mid)
                    grad=[poly(x) for x in jac.inv()*eq]
                    checks.extend(grad+[-x for x in grad])
                print(sign,ca,cb,cover(checks,symmetric),flush=True)




def local_curvature():
    A,B=next((A,B) for code,A,B in pieces(-1,1,f) if code=="++-+")
    C,D=next((C,D) for code,C,D in pieces(-1,d*d,g) if code=="++-+")
    gap=poly(setup("++-+","++-+",A,B,C,D)[0])
    center={d:1,f:h,g:h}
    if any(sp.factor(e.as_expr().subs(center))!=0 for e in [gap,*[gap.diff(x) for x in (d,f,g)]]):
        raise ValueError("Symmetric manifold")
    # Use the same fixed basis throughout each panel. The signed diagonals
    # and off-diagonal bounds imply a positive definite congruent Hessian.
    coords=(d,f,g)
    mat=[[gap.diff(i).diff(j) for j in coords] for i in coords]
    def visit(lo,hi,depth):
        mid=(lo+hi)/2
        vals={d:1,f:mid,g:mid,h:mid}
        H=sp.Matrix([[p.as_expr().subs(vals) for p in row] for row in mat])
        L,diag=H.LDLdecomposition(hermitian=False)
        if min(diag.diagonal())<=0:
            raise ValueError("Indefinite symmetric optimum")
        W=L.inv()
        box=[(Q(".995"),Q(1)),(lo-Q(".005"),hi+Q(".005")),(lo-Q(".005"),hi+Q(".005")),(lo,hi)]
        bars={}
        for i in range(3):
            for j in range(i,3):
                entry=sum((mat[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),sp.Poly(0,*axes))
                arr,scale=coefficients(entry,box,with_scale=True)
                bars[i,j]=Q(int(arr.min() if i==j else abs(arr).max()),scale)
        if all(bars[i,i]>0 for i in range(3)) and all(4*bars[i,j]**2<bars[i,i]*bars[j,j]
                    for i in range(3) for j in range(i+1,3)):
            return 1
        if depth>=9:
            raise ValueError(f"Local curvature unresolved on {lo,hi}")
        return visit(lo,mid,depth+1)+visit(mid,hi,depth+1)
    print("symmetric curvature",visit(*Hbox,0),flush=True)


def branch():
    vv=v.subs(s,sx)
    def positive(expr,domain):
        p=poly(expr)
        positive_cover([sp.Poly(p.as_expr(),h)],[domain])
    for expr in (scale,sp.diff(lam,h),sp.diff(V,h)):
        positive(expr,Hbox)
    if not lam.subs(h,Hbox[0])<0 or not V.subs(h,Hbox[0])<vv<V.subs(h,Hbox[1]):
        raise ValueError("Branch endpoints")
    if not lam.subs(h,Q(".20"))>0 or not V.subs(h,Q(".20"))<vv:
        raise ValueError("Positive disappearance parameter")
    positive(scale-Q(".62"),Hbox)
    if not (Q(11,13)**2>1-3*(1-sx)/4):
        raise ValueError("Compact r<12")
    print("branch endpoints and derivative signs",flush=True)


if __name__=="__main__":
    branch()
    local_curvature()
    global_cover()
