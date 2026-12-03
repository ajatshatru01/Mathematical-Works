"""Exact search bounds for global minimizers, normalized to 0<I<=1."""
import sympy as sp

def compact_bounds(S,I,lam):
    S,I,lam=map(sp.sympify,(S,I,lam))
    if not (0<S<1 and 0<I<=1 and lam>0):
        raise ValueError('Require 0<S<1, 0<I<=1, lambda>0.')
    q=1-S
    mu=q/2
    v=q/3-q**2/4
    rho_a=sp.sqrt(3*I*v/q)
    rho_c=sp.sqrt(3*v/q)
    Ua=(1+rho_a)/(1-rho_a)
    Uc=(1+rho_c)/(1-rho_c)
    T=sp.sqrt(I*v/(2*lam))
    return dict(a=(sp.S.Zero,Ua),c=(sp.S.Zero,Uc),t=(sp.S.Zero,T),
                b1=(-Ua-T,sp.Min(mu+T,sp.sqrt(I*v)/S)),
                b2=(-Uc-T,sp.Min(mu+T,sp.sqrt(v)/S)),axis=I*v)
