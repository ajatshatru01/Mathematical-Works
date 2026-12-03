# Explicit search bounds and exact bias elimination

Date: 2026-11-28. Status: ANALYTICALLY_PROVED for B1–B5 below; exact computational checks are specified separately. Dependencies are the scalar residual theorem, scalar lower bound, axis optimum and existence theorem already recorded. All claims use 0<S<1; q=1-S, mu=q/2 and v=q/3-q^2/4.

## B1. Explicit compact domain for every global minimizer

Assume 0<I<=1 and lambda>0. Put

    rho_a=sqrt(3Iv/q), rho_c=sqrt(3v/q),
    U_a=(1+rho_a)/(1-rho_a), U_c=(1+rho_c)/(1-rho_c),
    T=sqrt(Iv/(2lambda)).

Both rho values are strictly below one because 3v/q=1-3q/4<1. Every global minimizer satisfies

    0<=a<=U_a, 0<=c<=U_c, ac<=T^2,
    -U_a-T <= b1 <= min(mu+T,sqrt(Iv)/S),
    -U_c-T <= b2 <= min(mu+T,sqrt(v)/S).

Proof: its loss is at most Iv, so F1<=Iv, F2<=v, and 2lambda ac<=Iv. For a>1, the scalar lower bound gives ((a-1)/(a+1))^2<=3Iv/q; taking the nonnegative square root and rearranging gives a<=U_a. Values a<=1 already obey the bound. The c proof is identical using F2<=v.

Every non-axis global minimizer minimizes each bias separately. The existing stationary-bias bounds give b in (s0,s0+t) for negative interference, and (s0-t,s0) for positive interference. Since -alpha<s0<=mu, the displayed uniform lower and upper bounds follow. The atom (X,Y)=(0,0) also gives S^2(b1)_+^2<=Iv and S^2(b2)_+^2<=v. Optimal axes have biases 0 and mu and satisfy the same bounds. A dead output has error q/3>v, so cannot occur at a global minimizer.

This is a compact domain containing ALL global minimizers, not a claim that every unrestricted sublevel set is compact. For a bounded rational polynomial search one can use rational outer bounds on these algebraic endpoints; exact inequalities a,c>=0 and ac<=Iv/(2lambda) remain available. In (t,r) coordinates r need not stay bounded as t tends to zero: treat axes separately rather than inventing a positive lower bound on t.

At S=1/2,I=1,lambda=1/100, U_a=U_c=(4+sqrt(10))/(4-sqrt(10)), T=5sqrt(30)/12, and both bias upper bounds may be taken as sqrt(15)/6. Reproduce with solver/compact_bounds.py.

## B2. Opposite-sign optimal bias is unique, including interfaces

For every alpha,beta>0, b -> F_S(alpha,-beta,b) has exactly one globally minimizing bias. It is the unique nondead stationary bias and lies in (s0,s0+beta), with s0 from the scalar theorem. This covers alpha>1 as well as alpha<=1.

Let h=H_alpha'/2 and K(b)=partial_b F/2. Conditioning on the atom and uniform component of Y yields

    K(b)=S h(b)+(q/beta) integral_{b-beta}^b h(s) ds.

The earlier sign argument excludes every nondead stationary bias outside (s0,s0+beta). On that interval h(b)>0 and h(b-beta)<=0. Furthermore h is strictly increasing on [s0,infinity): when alpha<=1 this lies in the affine branch; when alpha>1, on (s0,0),

    h'(s)=q[1+(alpha+1)s/alpha^2] >= q/alpha>0,

and on (0,infinity) h'=1. The continuous h may have a derivative jump at zero, but remains strictly increasing. Therefore K is strictly increasing on (s0,s0+beta): its atom term is strictly increasing and its integral term has derivative (q/beta)[h(b)-h(b-beta)]>0. K(s0)<0 and K(s0+beta)>0. It has exactly one zero, which is the unique global minimizer because the dead plateau is worse and the objective grows at +infinity.

This proof does not assume that averaging arbitrary single-crossing functions preserves uniqueness. It uses the explicit uniform integral and the atom at its RIGHT endpoint. For positive interference the atom is at the left endpoint, where h need not be increasing; the same proof does not apply. Positive-sign bias uniqueness remains UNRESOLVED.

## B3. Independent moment representation

Let M=E[(aX+zY+b)_+^2]. Its atom, edge and square antiderivatives give exactly the truncated-power formula requested in the directive. Differentiation under the expectation is legitimate: the squared positive part is C1 and X,Y are bounded. Thus partial_a M=2E[X(aX+zY+b)_+] and

    F=q/3+M-partial_a M.

algebraic/unified_loss.py implements this derivation independently of the cross-moment formula. Symbolic subtraction verifies agreement for all chamber formulas and their first derivatives. At interfaces all differing terms have powers at least two, so values and first derivatives agree. At z=0 use the scalar H formula; at a=0 independence gives F=v+E[((zY+b)_+-mu)^2]. These limits also follow by dominated convergence on bounded parameter sets; the implementation deliberately rejects a=0 or z=0 instead of evaluating singular rational expressions.

## B4. Reverse stationary parameterization

For t,r>0, a=tr,c=t/r,z=sigma*t. Holding biases fixed, let D_i denote signal derivatives and E_i derivatives in the positive amplitude t for the chosen sign. At every non-axis global minimum the bias derivatives vanish and

    partial_r J=t D1-I t D2/r^2=0,
    partial_t J=r D1+I D2/r+E1+I E2+4lambda t=0.

Therefore aD1=IcD2. Since the established necessary condition gives D1,D2<0, division is valid and

    I=aD1/(cD2),
    lambda=-[2aD1+t(E1+I E2)]/(4t^2).

The identities are checked symbolically. They parameterize stationary configurations; no global-optimality conclusion is inferred from them. Current implementation retains (a,t) for existing systems; no polynomial-degree advantage of (t,r) is claimed yet.

## B5. Exact rational-input bias subsolver

For rational S in (0,1), alpha>0 and signed z, solver/bias_roots.py enumerates all real roots of each chamber's bias-derivative polynomial inside the proved compact bias interval, includes every interface, and compares their exact algebraic objective values. Nonzero z bounds are (s0,s0-z) for z<0 and (s0-z,s0) for z>0. At z=0 the scalar formula supplies the unique minimum directly. The interval endpoints are included conservatively, although they cannot minimize when z!=0.

Every smooth interior minimum is stationary, every interface is retained, the dead plateau is excluded, and the bias objective attains its minimum. These facts prove exhaustiveness of the candidate procedure whenever it returns successfully. It uses exact algebraic-number arithmetic for comparisons and raises UNRESOLVED on an undecided comparison or a flat interval. It currently accepts rational inputs only. It is a bias solver, not a solver for the remaining weights.

Exact tests cover (S,alpha,z)=(1/2,1/2,-1), (1/2,1,-1), (1/2,2,-1), (1/2,2,1), (1/2,1/2,1), with independent derivative substitution. Opposite-sign tests each return exactly one bias. No conjecture was disproved by this finite test set.
