# Independent certificate regeneration at (1/5,1,1/200)

Date: 2026-11-30. Status: EXACT_COMPUTATIONAL_CERTIFICATE. Independent replay completed with 28,493 leaves and no unresolved region, proving exactly four global weight configurations at this parameter triple. The first full replay took 50.019 seconds; see certificates/asymmetric-fifth-global-replay.json. This is a computer-assisted proof, not a Lean formalization or novelty claim.

## Exact problem and candidate

Fix S=1/5, I=1 and lambda=1/200. Use a=w1^2, t=abs(w1*w2), c=t^2/a and the two biases, with a,t>0. Equal-importance feature swap allows the orientation a>=c, equivalently a>=t. Simultaneous weight reversal is also an exact symmetry.

The rational box in certificates/asymmetric-fifth-root-box.json defines the asymmetric candidate. Its equations are the four partial derivatives of the independently reconstructed truncated-power loss in chambers (++-+,++++), with negative cross weight. The approximate coordinates are a=0.990611949243864, t=0.202532394877420, b1=0.076329530669428, b2=0.464449712976549. These decimals are explanatory, not certificate endpoints.

The independent checker computes a rational inverse C of the exact center Hessian. For T(x)=x-C*gradient(L)(x), outward interval arithmetic proves that T maps the entire closed rational box strictly into itself and that its derivative has infinity norm below one. The contraction theorem gives a unique fixed point; invertibility of C makes it a unique stationary point. The box lies strictly in the claimed analytic chambers. Positive interval bounds on every leading principal Hessian minor prove strict positive definiteness throughout the box, hence the stationary point is a strict local minimum. Every arithmetic input is rational; python-flint Arb at 100 decimal digits supplies outward bounds, not an unvalidated floating-point residual.

See solver/interval_stationary_replay.py, experiments/check_asymmetric_root_box.py, and certificates/asymmetric-fifth-root-replay.json. The old numerical center supplies a discovery hint only. Changed regularization, wrong chambers, inexact bounds and axis-crossing boxes are rejected by the new tests. Global optimality does not follow from this local argument.

## Exact search window

Put U=106593/1000000 and v=8/75. The center of the submitted rational coordinate box is an actual feasible network configuration with exact loss below U<v. Thus axes cannot be globally optimal and any global minimizer has loss at most U.

The scalar reconstruction lower bound and interference monotonicity give, for any biases and either cross sign:

- If 0<t<=1/10000 and a>=t, then c=t^2/a<=t and F(c,z,b2)>=v*(1-t)^2>=v*(1-1/10000)^2>U.
- If t>=33/10, the regularization term t^2/100 alone exceeds U.
- If a>=5, the scalar optimum (4/15)*(a-1)^2/(a+1)^2 exceeds U and increases with a.

Therefore every oriented global minimizer lies in the closed rectangle

    1/10000 <= t <= 33/10, 1/10000 <= a <= 5, a>=t.

All inequalities and the exact rational witness are checked by experiments/verify_asymmetric_window.py. The root proof is not needed to establish this window.

## Exhaustive proof tree and interfaces

The generator supplies rational binary splits and proof hints, retaining unresolved leaves. The independent checker requires the fixed rectangle in BOTH signs; every split must be strictly interior, and both closed children must be present. Its leaves use only orientation exclusion, exact scalar lower bounds, uniform bias brackets plus loss/gradient exclusion, explicit positive-bias interval coverage, or containment in the fixed convex neighborhood of the certified root. No pruning counter is interpreted as coverage.

At a global minimizer each coordinate reconstruction loss is at most U<v. Dead biases are excluded. Negative-interference optimal-bias uniqueness and the corrected positive-interference sublevel structure justify the verified derivative brackets. The latter also restricts competitive biases to -alpha<b<=mu=2/5. A positive-bias cover verifies this whole interval and excludes each subinterval by the lower barrier, a nonzero derivative, or reconstruction loss above U.

The interval loss/gradient bounds use every compatible closed chamber. The loss is C1 across activation interfaces and the piecewise Hessian bounds justify the Taylor enclosure along line segments. No interface is discarded. The parameter-specific kernel was independently compared with the exact moment formula for value, all four gradient entries and the full Hessian at six points; its chain-rule structure is the same audited structure used in the target proof. Exact symbolic chamber formulas and their derivatives were separately validated.

For a linear-gradient exclusion the certificate supplies an exact rational row c. With center m and an interval Hessian H enclosing every point on the box, the checker bounds c*gradient(L)(m)+c*H*(x-m), combining Hessian entries BEFORE interval multiplication. If this interval omits zero, no stationary point can lie in the box. The numerical inverse-Hessian hint used to choose c needs neither accuracy nor invertibility: every rational c defines a valid necessary equation at a stationary point. A zero row cannot exclude anything and is explicitly rejected by the check. This eliminated the dependency inflation that made separate gradient-coordinate bounds inefficient.

## Global conclusion

The small certified root box is strictly inside the fixed larger convex box in solver/asymmetric_replay_kernel.py. A fixed rational congruence and outward diagonal-dominance check prove the full Hessian positive definite throughout that larger box. Consequently it has at most one stationary point; the independently certified root supplies existence.

The completed two-sign exclusion tree forces every global minimizer into this neighborhood. Existence of a global minimum therefore forces that unique stationary point to be the unique oriented global minimizer. Strict a>t throughout the neighborhood gives exactly four distinct original configurations: simultaneous weight reversal and feature swap applied to (sqrt(a),-t/sqrt(a),b1,b2). The separate local checker intentionally reports global_optimality_verified=false; it is the exhaustive global replay that establishes the stronger conclusion.

Replay from the problem directory with `python experiments/reproduce_asymmetric.py`, using requirements-replay.txt. The bundle pins every replay source and mathematical input, checks package versions and verifies unchanged input hashes after execution. No search generator, NumPy, numerical optimization or local research harness is required for replay. Fresh reports are written only under experiments/output/.

This is regeneration of an earlier claimed result, not a novelty assertion. Other parameter triples and the full phase diagram remain separate obligations.
