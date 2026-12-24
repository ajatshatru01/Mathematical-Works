"""Uniform high-sparsity exclusions and weight bounds at equal importance."""
from check_central_rays import Q,sp,s,q,v,A0,B0,h
from integer_bernstein_cover import positive_cover

def verify():
    r=Q(2,3)
    trial=2*q/3-4*r*B0.subs(h,q/2)+2*r*r*A0.subs(h,q/2)
    gaps=[v-trial-v*r*r, (1-(q/(2-q))**2)*v-trial]
    # For lambda<=q/12 compare at the unit symmetric weights and zero biases.
    # Otherwise t^2<2. When r>=25, the weak squared weight is <=2/25.
    gaps.extend([q*Q(24,26)**2/3-(q/6+q*q/3),
                 q*Q(24,26)**2/3+v*Q(23,25)**2-v])
    for gap in gaps:
        n,den=sp.fraction(sp.cancel(gap/q))
        print("uniform margin",positive_cover([sp.Poly(n*den,s)],[(Q(".76338"),Q(1))]))
if __name__=="__main__":
    verify()
    import probe_low_chambers
    probe_low_chambers.band=(Q(".76338"),Q(".9"))
    probe_low_chambers.verify()
