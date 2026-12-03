# Independent certificate at (4/5,5,1/100)

Date: 2026-11-30. Status: unverified until the complete cover passes independent replay. The stationary root alone is already verified. No global or novelty claim follows from that local result.

Use a=w1^2, t=|w1*w2|, c=t^2/a. The objective is F(a,epsilon*t,b1)+5*F(c,epsilon*t,b2)+t^2/50, with epsilon in {-1,1}. Both feature orientations are retained: unequal importance does not permit discarding a<t by feature-swap symmetry. Simultaneous weight reversal remains a symmetry.

The rational box in unequal-four-fifths-root-box.json has negative interference and chambers (++--,++-+). Its approximate coordinates are a=0.496624856469001, t=0.716968866714275, b1=0.0594427199621453, b2=0.00531288141716677. The independent moment-based contraction checker proves a unique stationary root inside the box and a positive definite Hessian. The center is an exact feasible point with loss below U=6478/125000<17/300, the axis optimum.

The scalar lower bound excludes t<=1/32: one of a,c is at most t, and its feature importance is at least one, giving loss at least (17/300)*(1-1/32)^2>U. Regularization alone excludes t>=2. The first-coordinate lower bound excludes a<=1/32 and a>=32, the latter using (1/15)*(a-1)^2/(a+1)^2>U. Therefore every global minimizer lies in the full rectangle 1/32<=t<=2, 1/32<=a<=32, with either sign. verify_unequal_window.py checks the rational witness and all bounds.

The independent replay requires both complete binary trees on this rectangle and rejects any orientation-exclusion leaf. Every leaf is a rational scalar exclusion, a verified bias cover, an interval loss or gradient exclusion, a rational linear-gradient exclusion, or containment in the fixed convex root neighborhood. Scalar lower bounds weight the second feature by five. Composite gradients and Hessians include that same factor on all second-feature terms, including the Hessian of c=t^2/a. Independent moment derivatives check the value and all first and second derivatives at six exact points with both signs.

At a competitive global point F1<=U<v and F2<=U/5<v. The negative-bias uniqueness theorem and corrected positive competitive-bias theorem justify stationary bias brackets. Explicit positive-bias covers use each coordinate's own weighted budget. All compatible closed chambers and their interfaces enter the interval bounds. The C1 loss and bounded piecewise Hessians justify the Taylor enclosures. A nonzero rational linear combination of gradient entries can exclude a box only if its independently recomputed outward interval omits zero.

Once the full cover passes, all global minimizers are forced into the fixed neighborhood, whose Hessian is uniformly positive definite. The independently certified root lies inside it. Global existence and strict convexity then identify that root as the unique global minimizer in (a,t,b1,b2,epsilon). Restoring the simultaneous sign choice gives exactly two weight configurations. Feature swap does not produce additional minimizers at this fixed importance.

Replay is `python experiments/reproduce_unequal.py` with requirements-replay.txt. The final frozen bundle must contain all inputs and replay sources, and an isolated replay must preserve their hashes before this result is marked verified.
