# Milestone 2: independent certificate audit

Date: 2026-11-29. **Status: unverified / incomplete.** This record supplements the frozen target replay instructions; it does not silently reduce the milestone to packaging one example.

## Verified scope

1. The Milestone 1 target bundle remains unchanged. Its complete global proof was independently replayed in a file-isolated folder in the preceding verification record.
2. `experiments/check_axis_family.py` checks the complete T11 axis family for rational parameters `0<S<1`, `I>0`, `lambda>=min(1,I)v(S)`, including equality. It verifies the exact axis loss, all required configurations, biases and signs. It uses only Python's standard library and returns UNRESOLVED below the theorem's bound. Its mathematical dependency is the analytic axis exclusivity proof in `scalar-reduction-theorems.md`, section T3, and the scalar lower bound used there. It is not an automated re-proof of those analytic lemmas.
3. `solver/exact_certificate_rules.py` checks selected-root existence/uniqueness, exact vanishing, rational-value equality, and constant-value identities on nonempty real algebraic sets. These are supporting proof rules, never global certificates by themselves.
4. `certificates/exact-tie-three-fifths.json` has an independently checked feasible non-axis point at S=3/5, I=1 whose loss is exactly 7/75, equal to the axis loss. All four first derivatives vanish. **Global coexistence is unverified.**

## Exact proof rules

An isolating interval has rational nonroot endpoints and exactly one distinct real root of the squarefree polynomial, as counted exactly by SymPy's real-root routines. Repeated roots of the original polynomial are allowed. A numerator vanishes at this selected root exactly when its gcd with the defining polynomial has one root in that interval. Rational expressions require separately checked nonzero denominators. Equality of two selected roots requires a common root in the intersection of their isolating intervals; sharing a polynomial is insufficient.

For a real algebraic set V defined by g_i=0, a constant-value certificate supplies polynomial identities N-cD=sum(u_i*g_i) and A*D-1=sum(v_i*g_i), plus an exact rational point of V. The second identity proves that D has no zero on V; the first then proves N/D=c everywhere on V. The witness proves real nonemptiness. These implications hold even for singular or nonreduced defining equations. They do not establish dimension, chamber feasibility, stationarity, connectedness, or exhaustive enumeration of components. The implemented rule accepts rational constants and rational witnesses; other cases remain unsupported.

## The exact stationary tie

Let r be the unique root in the rational interval stored in the tie certificate of

    74089325*r^7 - 107309767*r^6 + 42172665*r^5 - 14205458*r^4
    + 6960013*r^3 + 8736*r^2 + 216320*r - 35152.

The certificate gives rational-coefficient polynomials B(r) and Lambda(r). The point is (w1,w2,b1,b2)=(sqrt(r),-sqrt(r),B(r),B(r)). The checker reconstructs the four-variable objective from the independent truncated-power loss, differentiates before substitution, and verifies the exact zero of the objective-minus-7/75 and every derivative by polynomial gcd/root tests. Exact rational interval evaluation proves r>0, 0<B(r)<r and Lambda(r)>0, so both coordinates lie strictly inside chamber ++-+ with no pole. The coordinates t=-w1*w2, a=w1^2 are a local invertible change of variables when w1,w2 are nonzero, so stationarity in (t,a,b1,b2) gives stationarity in the original weights and biases.

The witness was derived from the existing candidate's r-polynomial: for f(r,b)=F_{3/5}(r,-r,b), eliminate b from f_b=0 and r*f_r+7/75-2*f=0, recover B by the linear Groebner relation, and reduce Lambda=(7/75-2*f)/(2*r^2) modulo the r-polynomial. The checker uses none of the generator's Groebner conclusions without verifying the resulting exact identities. A perturbation of Lambda by 10^-100 fails replay. This certifies an existing candidate more strongly; no novelty claim is made.

## Disproved legacy coverage claim

The old `_analyze_pos_dim_curve` claimed complete resolution by sampling projection intervals. Take the synthetic polynomial loss

    J(a,t,b1,b2)=(t-1/2)^2+(b1-1)^2+(b2-2)^2

on 1/4<=t<=3/4, 1/2<=a<=4. The stationary set contains the entire vertical curve t=1/2,b1=1,b2=2, including the interior witness a=1. The old routine returned RESOLVED with no components: it samples t=1/2, finds the substituted curve polynomial identically zero, and skips the fiber. This is an exact counterexample to that generic algorithm's coverage claim, not a counterexample to a MAIS theorem or an assertion that this curve occurs in the MAIS objective.

The old sampler is preserved as `_sample_pos_dim_curve`, explicitly marked UNVERIFIED_SAMPLES. The production component entry point returns UNRESOLVED. The general zero-dimensional fallback also no longer upgrades projection roots and interval residuals to common-root existence or exhaustive fiber coverage. A certified lift or independently replayed exclusion cover is still required. These changes do not touch the target bundle.

## Replay

Use the versions in `requirements-replay.txt`. From the problem directory:

    python experiments/replay_certificate_rules.py
    python experiments/reproduce_certificate.py --integrity-only

The supplementary manifest pins the inputs and sources, and replay checks their hashes before and after executing the tests. Output goes only to `experiments/output/certificate-rules-report.json`. Package installation is not performed. The target replay remains a separate command in REPRODUCIBILITY.md. The historical `test_phase2_solver.py` includes superseded general-global acceptance expectations and writes generated certificates; it is not the acceptance suite for this milestone.

## Requirements still open

- For a general isolated candidate, certify a common multivariate root and its unique lift, with all denominator and chamber/interface conditions; projection-root boxes alone are insufficient.
- Exhaustively cover all competing regions and exceptional fibers, including vertical components and singular intersections; attach checkable nonemptiness and objective proofs to each feasible component.
- Apply those certificates to historical global/coexistence claims before reinstating them. Exact equality and stationarity alone cannot exclude a lower objective elsewhere.

Thus the reproducible target, rational axis family and exact stationary tie are established at the stated scopes. The general certification milestone cannot yet be marked complete.
