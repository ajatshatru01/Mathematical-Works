"""Certify the orientation of all folds of the dense stationary family."""
from flint import arb,ctx
from integer_bernstein_cover import coefficients,packed,packed_halves
from check_dense_stationary_shape import E,U,N,D,d,f,s,q,Q,sp
ctx.prec=96
domain=[(Q(0),Q(11,20)),(Q(0),Q(1)),(Q(0),Q(1,4))]
def table(expr):
    values,scale=coefficients(sp.Poly(expr,d,f,s),domain,with_scale=True)
    return packed(values),arb(max(1,int(abs(values).max())))/(int(scale)*(1<<53))
def verify():
    V=sp.cancel((U-q*d*E/72)/d**2)
    exprs=[e.diff(d,i).diff(f,j) for e in (E,V,N,D)
           for i,j in [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]]
    tables,factors=zip(*(table(e) for e in exprs))
    def visit(tables,depth):
        row=tables[0]
        if row[0].min()>0 or row[1].max()<0:
            return 1
        vals=[arb(int(lo.min())).union(arb(int(hi.max())))*c for (lo,hi),c in zip(tables,factors)]
        e,ed,ef,edd,edf,eff,x,xd,xf,xdd,xdf,xff,n,nd,nf,ndd,ndf,nff,b,bd,bf,*_=vals
        if ef>0 and n>0 and b>0:
            slope=-ed/ef
            u=xd+xf*slope
            w=nd+nf*slope
            ratio=x/n
            derivative=u-ratio*w
            # t=d*N/D. Restrict d to each box when checking monotonicity.
            tprime=n*b+region_d[depth]*(w*b-n*(bd+bf*slope))
            if tprime>0:
                if derivative>0 or derivative<0:
                    return 1
                bend=-(edd+2*edf*slope+eff*slope**2)/ef
                xu=xdd+2*xdf*slope+xff*slope**2+xf*bend
                nw=ndd+2*ndf*slope+nff*slope**2+nf*bend
                if xu-ratio*nw<0:
                    return 1
        if depth>=51:
            raise ValueError((depth,region_d[depth],derivative,tprime))
        axis=depth%3
        children=zip(*(packed_halves(pair,axis) for pair in tables))
        return sum(subvisit(child,depth,axis,k) for k,child in enumerate(children))
    def subvisit(child,depth,axis,k):
        left,right=ends[depth]
        if axis==0:
            mid=(left+right)/2
            left,right=(mid,right) if k else (left,mid)
        ends[depth+1]=left,right
        region_d[depth+1]=interval(left,right)
        return visit(child,depth+1)
    def interval(l,r):
        return (arb(int(l.p))/int(l.q)).union(arb(int(r.p))/int(r.q))
    ends={0:domain[0]}
    region_d={0:interval(*ends[0])}
    print("fold orientation and interference",visit(tables,0),flush=True)
if __name__=="__main__":
    verify()
