# Corrected Peano identity and its exact domain

Date: 2026-11-27. Status: `verified` for the identity and dominance domain proved below. The remaining L5c-rem region is `unverified`.

Fix alpha,beta>0, S in (0,1), q=1-S and mu=q/2. Use the scalar H_alpha from scalar-reduction-theorems.md, and let phi(s)=E[((1-alpha)X-s)^2]-H_alpha(s). This is C1, with locally absolutely continuous derivative. Almost everywhere,

    phi''(s)=2                                      for s<-alpha,
             2S-2q(alpha+1)s/alpha^2                for -alpha<s<0,
             0                                      for s>0.

There are no Dirac masses in phi'', because phi' is continuous. The jumps of the displayed density at -alpha and 0 do not invalidate its integral representation.

The correct kernel is the FIRST stop-loss difference, with this order:

    K(t)=E[(q-Y-t)_+ - (Y-t)_+].

It is zero outside [-S,1], and inside is

    K(t)=q(t+S)^2/2                 for -S<=t<=0,
         S^2(q-2t)/2               for 0<=t<=q,
         -q(1-t)^2/2               for q<=t<=1.

Hence K(q-t)=-K(t), its integral over the real line is zero, and K is strictly positive on (-S,mu), strictly negative on (mu,1). These properties follow directly from the three formulas. The review's suggested first-stop-loss expression had its order reversed; the definition here matches the existing code's piecewise formulas and the correct sign of the identity.

Let Z_plus=b+beta Y and Z_minus=b+beta(q-Y). Their first two moments agree. Their quadratic reconstruction losses therefore agree, and

    Delta=F(alpha,+beta,b)-F(alpha,-beta,b+beta q)
         =E[phi(Z_minus)-phi(Z_plus)]
         =beta integral_R K((s-b)/beta) phi''(s) ds.

Proof of the last equality: take a finite lower endpoint below the supports of both Z variables, write phi(z) as its affine Taylor term plus integral (z-s)_+ phi''(s) ds, and take the difference. The affine terms vanish by matching means. The integrals are on a finite interval, so interchange with expectation is justified. This is a general identity, not a check at a sample point.

Set m=b+beta mu and s_star=-alpha^2/(alpha+1). If m>=s_star, Delta>=0. To see this, first suppose s_star<=m<0 and subtract the constant C=phi''(m)<=2 from the integrand over the WHOLE real line. For s<m the density phi''(s)>=C: it is 2 on the far-left interval and decreases down to C on the middle interval. For s>m it is <=C, eventually becoming zero. These signs align with those of K((s-b)/beta), so the product is nonnegative. For m>=0 use C=0 and the support phi''=0 on the positive half-line; wherever phi''>0 the kernel is nonnegative. Integration proves the claim.

The inequality is strict when b<beta S: the support reaches a negative s, and either a nonempty interval around m in (-alpha,0) has strictly matched signs, or (when m>=0) there is a negative interval with both factors positive. At m=0 the latter argument applies. When b>=beta S, both shifted inputs are nonnegative, phi vanishes there and Delta=0.

This repairs the earlier squared-kernel definition, unsupported delta mass, and overbroad strictness claim. It does NOT establish dominance in m<s_star, and it does not alone prove that simultaneous sign-flipping improves both coordinates when their biases lie outside the proved domain.
