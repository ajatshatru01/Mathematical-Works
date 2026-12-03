# Exhaustive algebraic critical-value reduction

Date: 2026-11-27. Status: `verified` as a reduction theorem and symbolic system generator. Status of parameter-space root isolation and the simplified phase diagram: `unverified` / not executed.

This method does not assume same-sign exclusion, positive optimal biases, a>=c, or the proposed three surviving chamber pairs. It provides an alternative route if those simplifications remain difficult.

## Rational objective on each chamber

For alpha>0, z!=0, define corners u=(b,alpha+b,z+b,alpha+z+b). Select a sign code e with four entries. On its closed domain (u_j>=0 for + and u_j<=0 for -), put P_j(k)=u_j^k for + and zero for -. Let

    Bx=(P_1(3)-P_0(3))/(3 alpha),
    Cx=[(P_1(3)-P_0(3))/3-b(P_1(2)-P_0(2))/2]/alpha^2,
    By=(P_2(3)-P_0(3))/(3 z),
    Bxy=[P_3(4)-P_1(4)-P_2(4)+P_0(4)]/(12 alpha z),
    J(d,l,h)=[(P_h(4)-P_l(4))/4-d(P_h(3)-P_l(3))/3]/alpha^2,
    Cxy=[J(b+z,2,3)-J(b,0,1)]/(2z).

Then exactly

    F_S(alpha,z,b)=q/3+S^2 P_0(2)+Sq(Bx-2Cx+By)+q^2(Bxy-2Cxy).

Proof: expand X^2-2X U_+ + U_+^2 and integrate separately over the atom, both edges and the square. Substitution U=alpha x+z y+b gives the displayed antiderivatives. They are valid for either sign of z, since the oriented denominator accounts for the integration direction. On interfaces P_j(k)=0 for either code, and all its first derivatives vanish because k>=2. Thus the formulas and first derivatives agree across closed chambers.

For z>0 the six open codes are ----, ---+, --++, -+-+, -+++, ++++. For z<0 they are ----, -+--, -+-+, ++--, ++-+, ++++. Their closures cover every bias, including coincident corner thresholds. Some code pairs are infeasible after tying weights; retain them with their sign inequalities, rather than assume feasibility.

## Seventy-two exact polynomial systems

Parameterize non-axis weights, up to simultaneous sign flip, by

    w1=sqrt(a), w2=sigma*t/sqrt(a), a>0, t>0, sigma in {-1,+1}.

Then c=t^2/a and z=sigma*t. For each of 36 code pairs for each sigma, form

    D=12 a^3 t^5>0,
    N=D[F_S(a,sigma*t,b1)+I F_S(t^2/a,sigma*t,b2)+2 lambda t^2].

After using the fixed chamber code, N is a polynomial. The generator checks this explicitly for all 72 systems. Critical points satisfy exactly

    a N_a-3N=0,  t N_t-5N=0,  N_b1=0,  N_b2=0,

together with a>0,t>0 and the eight corner-sign inequalities. Adding N-ell*D=0 records the candidate loss ell. The second coordinate's inequalities can be multiplied by a>0 to make them polynomial without changing their signs.

There is no omitted separate boundary KKT problem: the original expected loss is C1 for a,t>0, and these variables parameterize an open set of non-axis weights. A global minimum on an activation interface is still stationary for the full C1 objective; adjoining chamber derivatives agree. Axis points t=0 are handled independently by their already proved optimum A=min(1,I)v.

## Exact finite-critical-value theorem

For fixed S in (0,1), I>0, lambda>0, let V be the union of feasible loss values from these 72 systems. Then V is finite and

    min L = min({A} union V).

All non-axis global minimizers are precisely the feasible roots whose loss equals this minimum, recovered by the displayed weights and their simultaneous negatives. Include the optimal axis families exactly when the minimum is A. Positive-dimensional sets of roots must not be discarded; they still have only finitely many critical loss values.

Proof: each rational N/D is smooth and semialgebraic on the open set a,t>0. The semialgebraic Sard theorem implies its critical values form a zero-dimensional semialgebraic subset of R, hence a finite set. Restricting to sign-feasible points cannot add values. Every candidate is an actual feasible network configuration. Conversely, existence of a global minimum for lambda>0 ensures either an axis optimum or a stationary non-axis configuration in at least one closed chamber. The two inequalities between the minima follow.

Imported theorem: Michel Coste, *An Introduction to Semialgebraic Geometry*, October 2002, Theorem 4.8, p. 66, states the semialgebraic Sard theorem for smooth semialgebraic maps between smooth semialgebraic manifolds. Here the domain is the open set a,t>0 and the target is R, so its hypotheses hold for each rational extension. Primary text checked live on 2026-11-27 at https://arxiv.org/pdf/2611.31550 (v1); author-hosted mirror https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf timed out.

## Remaining implementation/proof work

The generator is not a real-algebraic solver. To turn this reduction into the requested readable phase diagram, isolate feasible real critical values, compare them uniformly in (S,I,lambda), and identify all equality and chamber-transition surfaces. Generic complex elimination alone is insufficient: it can retain infeasible roots, omit special fibers after division, or miss positive-dimensional critical sets. A certified CAD/real-root workflow or further analytic reduction is still required. This report does not call an unexecuted elimination a solved phase diagram.
