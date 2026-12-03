# Milestone 1: independent global proof at (1/2,1,1/100)

Completed 2026-11-29. Status: EXACT_COMPUTATIONAL_CERTIFICATE, with the analytic arguments below. Independent full replay passed in 112.21 seconds with zero unresolved leaves; see certificates/target-milestone1-replay.json. This is a computer-assisted proof, not a complete Lean formalization or external peer review.

## Target and complete minimizer set

X,Y are independent with law (delta_0+Uniform[0,1])/2. The objective is the two-output squared reconstruction error with I=1 plus w1^2*w2^2/50. All weights and biases are free real variables.

Let r be the real root in the rational isolating interval recorded in certificates/symmetric-half-1-001.json of

    3524994056*r^7 +6851111324*r^6 -2981621514*r^5
    -4897499051*r^4 +3070499056*r^3 -1975132200*r^2
    +350442500*r -16843750.

Let b=B(r), with the exact rational polynomial B stored in that certificate. The complete set is

    (w1,w2,b1,b2)=(sqrt(r),-sqrt(r),b,b)
                 or (-sqrt(r),sqrt(r),b,b).

Diagnostic decimals: r approximately 0.779938506846476, b approximately 0.145616135255475, objective approximately 0.0909289249610506. The decimals carry no proof weight.

## Proof obligations and their verification routes

1. **Existence and initial compactness.** The positive-regularization existence theorem applies. T40 gives 13/200<t<107/50. Feature swap at I=1 permits a=max(w1^2,w2^2)>=t and c=t^2/a; T23 gives a<9. A rational-coordinate feasible witness has objective below U=91/1000, which is below the axis value 5/48. Hence a global minimizer is non-axis and has both individual output losses below 5/48.

2. **First exhaustive cover.** check_target_cover.py verifies the fixed closed rectangle, all binary splits, scalar-loss exclusions and orientation exclusions. Every remaining candidate projects into one of the 1933 pending boxes in target-scalar-cover.json. Both cross-weight signs remain to be considered.

3. **Bias brackets preserve every competitive minimizer.** For negative interference, the proven unique nondead bias stationary point is the unique global bias minimum. For positive interference, the lower-region barrier excludes b<=-alpha whenever F<5/48. On b>-alpha, F'' is increasing on (-alpha,0), has an upward jump at zero, and is constant positive on (0,infinity): equivalently F' is convex on this upper region. Thus there is at most one upward zero crossing of F', hence at most one upper local minimum. A bracket with lower endpoint >-alpha, strictly negative F' at its lower endpoint and strictly positive F' at its upper endpoint contains that minimum. This argument uses one-sided curvature at zero, not a nonexistent ordinary F'' there. The lower-region SOS needs the factor q identified in the audit; the exact code already checks the correct identity.

   For every retained weight box, target_replay_kernel.py checks these endpoint derivative signs for **all** alpha,t in that box using outward interval arithmetic. Numerical bias estimates are generator hints only and are not imported by the checker. If either sign check fails, the region cannot be disposed of by this route.

   An alternative positive-sign route covers the entire potentially competitive bias interval [-alpha_max,1/4] for either output. The lower-region barrier excludes b<=-alpha; stationarity gives b<s0<=1/4. Each closed subinterval is excluded only by that barrier, a strictly nonzero bias derivative, or a strict output-loss lower bound above U. This avoids relying on the location of a numerical bias hint. Both children of every bias split are replayed, so no candidate can disappear between intervals.

4. **Full loss and stationary-point exclusions.** In coordinates (t,a,b1,b2), J=F(a,sigma*t,b1)+F(t^2/a,sigma*t,b2)+t^2/50. The kernel uses the chain rule with derivatives of c=t^2/a: c_t=2t/a, c_a=-t^2/a^2, c_tt=2/a, c_ta=-2t/a^2, c_aa=2t^2/a^3. It encloses the full Hessian over each box and evaluates centered Taylor bounds for loss and gradient. Every compatible activation chamber is included in the interval hull. The loss is C1 and piecewise C2 with bounded one-sided Hessians on these positive-a,t boxes, so the integral Taylor bound remains valid across interfaces. A strict lower bound J>U excludes the box; a gradient component excluding zero excludes a global minimizer. A true global minimizer is stationary in the full open coordinates even when its representative lies on the orientation boundary a=t.

5. **One surviving convex neighborhood.** The fixed closed rectangle is

       t,a in [7799/10000,78/100],
       b1,b2 in [14558/100000,14565/100000].

   It lies strictly inside (++-+,++-+) with negative cross-weight. A fixed invertible rational lower triangular matrix P is used to certify strict positive diagonal dominance of P H P^T throughout this convex rectangle; hence H is positive definite there. The matrix is recorded literally in the proof kernel, and all verification uses outward interval arithmetic. The exact algebraic root is in the strict interior and all four gradient components vanish, checked modulo its defining polynomial by certify_target_local_minimum.py. check_symmetric_certificate.py independently reconstructs the moment formula and isolates the relevant algebraic root. Thus the rectangle contains exactly one stationary point in (t,a,b1,b2).

6. **Complete replay, not candidate-only checking.** check_target_bias_cover.py requires exactly the set of pending root boxes from the independently checked scalar cover, with one complete split tree for EACH sign. It reconstructs closed child boxes, verifies every bias bracket and leaf reason, and rejects any pending leaf. The checker does not import the generator or its heuristic root solver. The shared proof kernel is a small deterministic interval evaluator; symbolic chamber identities and a separate moment-based check of the composite derivatives validate its mathematical inputs.

Replay succeeded: every global minimizer must be the unique stationary point in the convex neighborhood. Existence ensures at least one global minimizer; therefore this point is globally optimal. Restoring the simultaneous weight-sign symmetry gives exactly the two configurations stated above. Feature swap gives no additional configuration here.

The replay verified 35,090 final leaves: 306 scalar exclusions, 18,172 full-loss exclusions, 628 orientation exclusions, 15,130 stationary-gradient exclusions, 265 inclusions in the convex neighborhood, and 589 complete positive-bias exclusion covers. These refine all 1,933 original pending boxes for both signs. Missing root coverage and invalid bias brackets were rejected. The original scalar checker also rejects deleted subregions, forged lower bounds and a changed root rectangle.

## Reproduction and scope

From the repository root, run the experiment scripts under research/mais-o51-smallest-superposition-model/experiments/:

    verify_task21_truncated_power.py
    verify_target_replay_kernel.py
    build_target_bias_cover.py
    check_target_bias_cover.py

The final checker replays the exact algebraic candidate and initial witness checks as subprocesses; run with Python assertions enabled. Arithmetic uses exact rational split endpoints and python-flint Arb with 40 decimal digits for generation and 60 for replay. Precision limits can cause rejection or unresolved output; they cannot justify accepting a sign whose interval includes zero.

This theorem concerns one parameter triple only. It does not establish the full half-slice or the full three-parameter phase diagram. No general novelty claim follows from this verification.
