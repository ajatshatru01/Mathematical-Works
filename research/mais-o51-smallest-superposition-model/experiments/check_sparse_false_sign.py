"""False-sign control on an independently enclosed, physical stationary root."""
from check_sparse_stationary_orbit import Q,sp,d,f,g,s,system,cover

def verify():
    eqs=system()[:2]
    fixed={d:Q(3,5),s:Q(17,20)}
    center={f:Q(".044450593"),g:Q(".306720869")}
    radius=Q(1,10**6)
    box=[(c-radius,c+radius) for c in center.values()]
    p=lambda v:sp.Poly(v,f,g)
    raw=sp.Matrix([row.as_expr().subs(fixed) for row in eqs])
    jac=raw.jacobian([f,g])
    pre=jac.subs(center).inv()*raw
    # Invertibility at the center is exact. Opposite face signs give a root
    # by the rectangle intermediate-value theorem (Poincare-Miranda).
    for j,var in enumerate((f,g)):
        for endpoint,sign in zip(box[j],(-1,1)):
            cover([p(sign*pre[j].subs(var,endpoint))],box)
    orientation=p(-jac.det())
    cover([orientation],box)
    a,b=map(p,raw)
    try:
        cover([a,-a,b,-b,-orientation],box)
    except ValueError as failure:
        if "Unresolved comparison" not in str(failure):
            raise
        print("false orientation rejected on certified root box")
    else:
        raise AssertionError("accepted reversed orientation on a nonempty root set")
if __name__=="__main__":
    verify()
