"""Exact endpoint cancellations for the fixed-sparsity stationary penalty."""
from check_sparse_tail_family import data, fraction
from check_sparse_normalized_ties import ctx, X, Y, Z, q, H, fmpq
from check_sparse_stationary_orbit import system,P,d
zero=X*0
half=fmpq(1,2)
def at(poly,var,val):
    args=list(ctx.gens());args[var]=zero+val
    return poly.compose(*args)
def cancel(num,den):
    g=num.gcd(den)
    return num//g,den//g
def penalty(upper):
    e,k,*_=data(upper)
    _,_,u,n,_,_=system()
    num,den=fraction(u,2*P(d**2)*n,upper)
    # Divide lambda by physical q, regularizing the small-ratio endpoint.
    num,rem=divmod(num,q);assert not rem
    if not upper:
        top=at(num,0,0)
        coeff,rem=divmod(top,2*Z-1);assert not rem
        num-=coeff*e
    fac=1-X if upper else X
    num,rem=divmod(num,fac);assert not rem
    num=num-den/3
    # At w=0 the equations are a nonsingular triangular system in Y,Z.
    e0,k0=at(e,3,0),at(k,3,0)
    ky=k0.derivative(1);ez=e0.derivative(2)
    top=at(num,3,0)
    nz=at(top,2,half)
    cz,rem=divmod(top-nz,Z-half);assert not rem
    ny=at(nz,1,half)
    cy,rem=divmod(nz-ny,Y-half);assert not rem
    assert not ny
    num=num*ez*ky-cz*(ky*e-e0.derivative(1)*k)-cy*ez*k
    num,rem=divmod(num,q);assert not rem
    return cancel(num,den*ez*ky)
def endpoint(num,upper):
    """Replace by an equivalent numerator with exact stationary endpoint value."""
    e,k,*_=data(upper)
    end=int(upper)
    if upper:
        by=fmpq(3,8)*(k-q*e/2)
        bz=by+e/2
        y0=zero+half
    else:
        bz=e/2
        by=fmpq(3,4)*(k+q*Z*e)
        y0=zero+half+q/8
    top=at(num,0,end)
    for j,b,val in [(1,by,y0),(2,bz,zero+half)]:
        assert at(b,0,end)==ctx.gens()[j]-val
        nx=at(top,j,val)
        coeff,rem=divmod(top-nx,ctx.gens()[j]-val);assert not rem
        num-=coeff*b;top=nx
    return num,top

def split_endpoint(n,b,upper):
    fac=1-X if upper else X
    n0=endpoint(n,upper)[1];b0=endpoint(b,upper)[1]
    a0,c0=cancel(n0,b0)
    nr,top=endpoint(n*c0-a0*b,upper)
    assert not top
    nr,rem=divmod(nr,fac);assert not rem
    return (a0,c0),cancel(nr,b*c0)

