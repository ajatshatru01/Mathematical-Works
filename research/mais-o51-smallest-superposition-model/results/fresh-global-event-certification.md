# Fresh global event certification from rational root proposals

Date: 2026-12-06. Status: **verified exact computational certificates with
the analytic justification below**. Final independent implementation audit
remains pending. These are fresh global comparisons, not output assembly
from previously accepted global winner lists.

## Scope and input contract

`solver/certified_event_v2.py` accepts rational `0<S<1, I>0`, an event kind,
a rational proposed joint-root center and radius, and two proposed chart
neighborhoods. Its input contains no accepted value, global-optimality flag,
winner count, phase sequence, or exclusion tree. The exact allowed keys are
checked. No existing global certificate is opened during certification.

The supported cases are two isolated, strictly feasible stationary orbits
with a transverse equal-loss event, or the weak common/affine activation
seam of one isolated orbit. The routine is a sufficient-certificate frontend:
failure is unresolved, not a proof that the event does not exist. Other
interfaces, singular events, positive-dimensional fibers, and algebraic
`S,I` inputs still require other exact methods.

The structural dependencies are the established positive-penalty existence,
opposite-sign, positive-bias and ordered six-chart coverage theorems, plus
the scalar signal bounds. It shares the model polynomial generator and
exact arithmetic primitives with existing code. Thus “fresh” means that
global exclusions are recomputed; it does not mean an independently
implemented mathematical foundation or a completed Milestone 7 audit.

## Fresh exact root and local uniqueness

For each oriented chart the generator reconstructs

```
J(rho,x,lambda)=K-2*rho*B+rho^2*T,
rho=B/T,
F=K-B^2/T,
E_j=2*B_j*T-B*T_j.
```

The strong and weak physical importances are `(1,I)` or `(I,1)`, with
`T=A+2*lambda*d^2` in both cases. The numerical values used to propose a
preconditioner have no sign authority: all accepted coefficients and bounds
are rational.

For a tie, the joint system consists of each branch's stationary equations
and the exact equality

```
(K0-K1)*T0*T1-B0^2*T1+B1^2*T0=0.
```

For an interface, the common branch's three stationary equations are
restricted to `g=1`. A strict contraction proves exactly one joint event
root in the proposed rational cube. Positive scales, sub-axis value and
physical feasibility are proved there; affine branches in a tie must satisfy
their weak-corner inequality strictly. Distinct ratios or distinct strict
feature orientations separate the two tie orbits.

Separately, uniform contractions in shape variables prove a unique
stationary root in each retained neighborhood for every penalty in the
joint root's rational penalty band. The exact event root is checked to lie
strictly inside these neighborhoods. This avoids confusing a gradient
interval containing zero with a proof of root existence or uniqueness.

At the interface, the common weak-bias equation is checked to equal
`2*m_weak*d^2*W`, where

```
W=mu*(T-B*d^2+B*d)-B*d.
```

At `g=1`, its vanishing says that the centered affine bias equals the common
physical bias `rho*d`. C1 matching of the original objective and weak-bias
stationarity identify the common and affine stationary descriptions. Local
uniqueness then makes them the same physical orbit, not two winners.

## Fresh compact bounds and global exclusion

At the band's upper penalty, a rational shape proposal supplies a feasible
physical trial of exact value `M<A`, where `A=min(1,I)*v`. Holding that
physical configuration fixed, decreasing penalty can only decrease its
loss. Thus `M` bounds the global minimum throughout the band.

Choose rational `U>1` and `0<c<1` satisfying

```
q*(U-1)^2 > 3*v*(U+1)^2,
A*(1-c)^2 > M.
```

The scalar bounds show that each squared signal at any global winner lies
strictly between `c` and `U`. In particular interference exceeds `c`, and
the squared magnitude ratio exceeds `c/U`. A smaller rational `dmin` gives
a compact comparison domain `dmin<=d<=1, 0<=f,g<=1`. The code derives these
bounds afresh from the supplied parameters and trial. It does not borrow
a ray-specific interference bound or an old exclusion region.

For every one of the six oriented charts, rational Bernstein subdivision
covers the complement of the retained neighborhoods. A subbox is discarded
only when an exact polynomial test is strictly positive. The available
tests prove at least one of:

* its optimized loss exceeds `M`;
* scale or interference violates a necessary positive bound;
* an original stationary equation or an exact rational linear combination
  of those equations is nonzero;
* swapping feature assignment strictly improves the objective;
* the centered affine weak bias violates its activation condition.

The swap test is the importance-dependent physical inequality
`(I-1)*(F2-F1)<=0`, valid also when `I>1` and vacuous when `I=1`.
The affine chart's unused third coordinate is only a covering device;
it never becomes a minimizing degree of freedom.

At the certified event, global existence and `M<A` force every minimizer
to be non-axis. Fresh exclusion puts it in a retained neighborhood; local
uniqueness identifies it with a certified root. At a tie the two feasible
roots have exactly equal values, so both are global. At an interface the
two descriptions coincide, so there is one global orbit. Simultaneous
weight reversal gives four or two configurations respectively. Neither
overlapping approximate losses nor a pre-existing count is used.

## Local direction and reconstruction

At a tie, interval bounds separate `d0*B0/T0` from `d1*B1/T1`. Along a
stationary branch the objective derivative with respect to penalty is
`2*t^2`, so this strict interference ordering determines the crossing
direction. The uniform exclusion and local stationary uniqueness rule out
another globally competitive branch in the certified neighborhood.

At an interface, exact bounds on the common branch's `g'` and the affine
branch's derivative of `W` must have compatible strict signs. For the tested
event both are positive: common is physical immediately below the event
and affine immediately above it. Their common endpoint is counted once.

For each winning shape reconstruct, in strong/weak order,

```
weights=(sqrt(rho), -d*sqrt(rho)), rho=B/T,
b_strong=rho*d*f,
b_weak=rho*d*(1-d)*g               for ++--,
b_weak=rho*d*(1-d+d*g)             for ++-+,
b_weak=mu*(1-rho*d^2+rho*d)        for ++++.
```

Swap coordinate labels for orientation 1 and include simultaneous weight
reversal. The exact minimum is `K-B^2/T` at the selected event root.

## Completed instances and controls

Both new certificates use `S=3/10, I=99999/100000`:

| Event | Global exclusion leaves | Signed configurations at event | Runtime |
|---|---:|---:|---:|
| Common/common exchange | 486 | 4 | 59.1 s |
| Common/affine activation | 175 | 2 | 26.3 s |

Reports: `certificates/fresh-generic-low-exchange-v2.json` and
`certificates/fresh-generic-activation-v2.json`. Rational proposal files are
`fresh-low-exchange-proposal-v1.json` and `fresh-activation-proposal-v1.json`.
Their centers and boxes originated from earlier research; they are treated
only as proposals and have no proof authority. The code reconstructs the
equations and all global comparisons from the parameters.

Every run rejects a displaced event root, a false Bernstein sign, and a
false uniform root-containment band. The strict feasible-trial improvement
also disproves an axis-optimality claim. Each run records named stages,
completed chart/slab counts, Bernstein work counters, independently sampled
CPU and memory, errors, checkpoints and exit status. Source hashes are
included in the final reports. No percent completion or ETA is inferred
from an unknown number of subdivisions.

The initial exchange-only v1 instance remains valid for its two finite
common chambers. V2 adds explicit affine feasibility for general ties,
crossing direction checks and dependency hashes; use V2 for new runs.

Reproduce from the repository root with fresh output names:

```
.venv/Scripts/python.exe research/mais-o51-smallest-superposition-model/solver/run_instrumented.py --log-dir research/mais-o51-smallest-superposition-model/experiments/output/fresh-event-replay --interval 10 -- .venv/Scripts/python.exe -X int_max_str_digits=0 research/mais-o51-smallest-superposition-model/solver/certified_event_v2.py --input research/mais-o51-smallest-superposition-model/certificates/fresh-low-exchange-proposal-v1.json --report research/mais-o51-smallest-superposition-model/certificates/fresh-event-replay.json --checkpoint research/mais-o51-smallest-superposition-model/experiments/output/fresh-event-replay/checkpoint.json
```

## Remaining scope

Fresh global comparison at a genuine tie and an activation interface is now
demonstrated through the parameterized procedure. This closes that specific
test obligation. It does not establish practical success on every input,
classify singular or positive-dimensional events, independently reproduce
the entire low ray, or finish Milestone 6. The next integration step is to
route exact event-root objects through the unified point/ray interface and
complete exceptional-case and whole-domain theorem reconciliation.
