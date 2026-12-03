# Independent global certificate at (1/3,1,3987/1000000)

Date: 2026-11-30. The certificate and independent replay establish exactly four global configurations, forming one orbit under simultaneous weight reversal and feature swap. This is a fixed-parameter computer-assisted proof, not a phase-boundary or novelty claim. See third-3987-global-replay.json for the actual replay outcome and timing.

Set a=w1^2, t=|w1*w2|, c=t^2/a. Equal importance permits a>=t. The candidate is the unique stationary root in third-3987-root-box.json, with negative interference and chambers (++-+,++-+). Approximate coordinates are a=0.9067167962239253, t=0.4171438134832241, b1=0.141209045487851, b2=0.408386639172999; decimals are descriptive only. The independent rational-box contraction checker proves root existence and uniqueness, strict chamber inclusion, and positive definite Hessian. The root box has radius 10^-10; the larger convex neighborhood used by coverage has radius 10^-6.

The exact rational center has loss below U=21898388051479037/200000000000000000<1/9, the axis optimum. For every possible bias and either sign the scalar reconstruction lower bound gives:

- t<=1/256 implies c<=t and a second loss at least (1/9)*(1-1/256)^2>U.
- t>=4 implies regularization (3987/500000)*t^2>U.
- a>=6 implies first reconstruction loss at least (2/9)*(a-1)^2/(a+1)^2>U.

Thus every oriented global minimizer lies in 1/256<=t<=4, 1/256<=a<=6, a>=t. The rational inequalities and witness are reconstructed in verify_third_window.py. This compact-domain argument does not assume that the numerical candidate is a root.

The two-sign binary cover has 47,348 leaves: 414 scalar exclusions, 504 orientation exclusions, 41,912 loss exclusions, 289 coordinate-gradient exclusions, 3,980 rational linear-gradient exclusions, 248 positive-bias covers, and one local-containment leaf. Every split covers both closed children. The checker refuses pending leaves, omitted regions, wrong thresholds, and invalid bias brackets. It does not import the generator or its numerical optimizer.

Each competitive coordinate loss is below v=1/9. Opposite-sign nondead bias uniqueness and the corrected positive-sign competitive-sublevel theorem therefore justify the endpoint-derivative brackets. Positive-bias covers explicitly check the full competitive interval -alpha<b<=mu=1/3. Every compatible activation chamber is retained in interval value, gradient, and Hessian calculations; shared interfaces are included. The C1 objective and piecewise Hessian bounds justify the Taylor enclosures across interfaces. These analytic dependencies are pinned in the bundle.

For a rational row c, a linear-gradient exclusion encloses c*grad L(m)+c*H(box)*(x-m). An interval omitting zero excludes stationarity. The generator's approximate inverse Hessian merely supplies c; the checker requires no accuracy assumption on that hint. The exact composite chain rule was checked against independent moment derivatives at six points, including both signs.

The only remaining box is inside a fixed convex neighborhood whose full Hessian is uniformly positive definite, proved by an outward interval congruence and strict diagonal dominance. The independently certified root lies strictly inside that neighborhood. Every global minimizer must therefore be this root, by global existence and uniqueness of a stationary point in a strictly convex region. Since a>t throughout the neighborhood, feature swap and simultaneous sign reversal produce exactly four distinct configurations.

The initial bounded generation pass left nine pending regions. Resuming only those regions completed the tree; no unresolved leaf was accepted as proof. Replay with `python experiments/reproduce_third.py`, using requirements-replay.txt. The bundle pins all mathematical inputs and checker sources and verifies that they remain unchanged. No local harness or search generator is needed.
