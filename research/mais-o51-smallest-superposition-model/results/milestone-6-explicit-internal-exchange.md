# Explicit unequal-importance internal orbit exchange

Status: **verified, exact computer-assisted local theorem**.
The completed certificate is `certificates/unequal-internal-exchange-v4.json`.

Fix S=76339/100000 and I=99999999/100000000. The selected exchange penalty
is near 0.03914565271402290545. Its exact definition is the seven polynomial
equations and rational box stored in the certificate, of radius 10^-40 in
six shape coordinates and lambda. Decimal values are only reading aids.

Throughout the rational penalty band in `unequal-exchange-band-v1.json`,
of width 2*10^-10 containing T, all winners are non-axis. This band contains
(T-gamma,T+gamma) for gamma=10^-10-10^-40. Below T there are two configurations
on the common-chamber branch; at T there are four configurations belonging
to two distinct sign orbits; above T there are two configurations on the
mixed-chamber branch. Feature 1 is stronger on both branches. The chambers
in original feature order are (++-+,++-+) and (++-+,++--), respectively.
Both biases are strictly positive. This is an exchange between two distinct
orbits, not an activation change along a single orbit.

The exchange claim is now joined continuously to the certified disappearance
endpoint below. The remaining open part of this ray is the interval from
zero to the left endpoint of the certified exchange neighborhood.

## Root selection, recovery and comparisons

Each chamber has scale-optimized loss F=K-B^2/Tc, where
Tc=A+2*lambda*d^2. Here Tc denotes the quadratic scale coefficient, not the
exchange penalty. The positive minimizing scale is rho=B/Tc. A stationary
shape satisfies E_x=2*B_x*Tc-B*(Tc)_x=0 for x=d,f,g.
Use separate triples x_s and x_a for common and mixed shapes. The first
six equations are their stationarity equations; the seventh is

    (Ks-Ka)*Ts*Ta - Bs^2*Ta + Ba^2*Ts = 0.

This equation is exact equality of objective values, with positive
denominators. The root box fixes all root choices, including the penalty;
it does not select a root by matching approximate loss values.

For either root recover w1=sigma*sqrt(rho), w2=-sigma*d*sqrt(rho), sigma=+1,-1.
In the common chamber set b1=rho*d*f, b2=rho*d*(1-d+d*g). In the mixed
chamber set b1=rho*d*f, b2=rho*d*(1-d)*g. The minimum loss is K-B^2/Tc;
the equality polynomial ensures that either root gives the same value at T.

## Existence and exhaustive global exclusion

The root proof is an exact seven-dimensional contraction. At the stored
rational center take the exact inverse Jacobian W. Absolute polynomial
coefficient bounds on |coordinates|<=2 bound the variation of W*DE from
the identity throughout the cube. Strict self-map and contraction
inequalities prove unique existence in the box. A displaced proposed tie
root is rejected. Exact interval bounds prove both recovered configurations
are feasible, have positive scale, and beat the axes strictly.

For completeness, every competitive squared signal is below 25. At d<.01,
the weaker squared signal c is below .0025. The scalar bounds force
.95<rho<1.25: below .95 the strong reconstruction loss exceeds the maximum
weak-feature improvement; above 1.25 its scalar lower bound does the same.
Thus interference t=rho*d<.0125. If the weak output is not fully active,
its prediction is at most c+2t<.028, giving weak loss at least
q*(1-.028)^3/3>v; even after its importance factor this beats the axis bound.
If it is fully active its bias is centered, and the loss excess over axes is
at least t^2*(n*v+2*lambda-2*n*v/.95), with n either I or 1. This is positive
throughout the stored penalty band; taking n=1 is the worst case since
1-2/.95<0. Each strict scalar inequality is checked rationally.

For .01<=d<=1 the six exhaustive oriented chamber charts cover all possible
non-axis winners, including interfaces. A fixed feasible common-chamber
trial gives a uniform objective upper bound. The Bernstein checker excludes
all shapes whose reduced loss exceeds it, or whose necessary stationary
equations are nonzero. For each retained neighborhood the stationarity
equations are multiplied by a fixed rational invertible matrix. Such a
preconditioner changes neither their zero set nor the exclusion's validity.

The global cover closes in 5,119 exclusion leaves. The common and mixed
feature-1-strong neighborhoods have positive-definite
reduced Hessians over the full rational boxes and penalty band. Hence each
contains at most one stationary point at a prescribed penalty, supplied at
T by the seven-equation root. The swapped common representation has d'>1
and is outside the ordered physical domain. The explicit change of chart is

    d'=1/d, f'=1-d+d*g, g'=1-d+d*f.

The checker verifies B'=B/d^2 and T'=T/d^4 exactly. The corresponding
stationary point is the same physical configuration; it is not a second
orbit. An additional strict curvature check excludes any alternative root
in that continued neighborhood.

The remaining swapped mixed neighborhood has unweighted weak-feature loss
strictly larger than its strong-feature loss, certified over the entire
box. Since I<1, assigning the lower loss to feature 1 strictly decreases
the objective. Thus this orientation cannot win. All other shapes were
already excluded. Existence of global minimizers and equality of the two
retained feasible values now prove that these two sign orbits exhaust the
global winners at T. A false global axis-optimality claim is rejected by
the actual Bernstein checker.

## Local crossing and multiplicity

The two interference magnitudes are approximately 0.5806451241 and
0.5715905510. The checker proves their strict order exactly on the root box
by clearing positive scale denominators. The envelope identity therefore
gives

    partial_lambda(Fs-Fa)=2*(t_s^2-t_a^2)>0.

Both stationary roots have positive-definite Hessians and interior biases,
so the implicit function theorem continues them locally. The global
exclusions persist over the stored penalty band, and the strict axis gap
persists near T. The two values therefore cross exactly once locally, from
the common branch to the mixed branch. Common sign reversal yields the
counts 2,4,2. Neither a merged root nor a continuous family occurs here.

The separate band certificate makes this neighborhood explicit. Exact
Bernstein bounds on the preconditioned stationary Jacobians prove a uniform
contraction for both branches throughout the rational penalty band. Both
branch losses remain strictly below the axes. Throughout the root boxes,
the common interference belongs to (.580,.582) and the mixed interference
belongs to (.571,.573), certified by polynomial comparisons. Thus the
strict value-slope order holds on the whole band, not just at the isolated
tie. Together with the preceding global exclusions this proves the stated
winner sequence on every penalty in the band. The uniform contraction
checker also rejects a deliberately false parameter-band containment.

## Replay

Use the repository virtual environment with `-X int_max_str_digits=0`, then
run `experiments/check_unequal_internal_exchange.py --input
certificates/unequal-internal-exchange-v4.json --report <fresh-path>` from the
problem directory. The option allows serialization of the large exact
contraction ratio; it changes no mathematical predicate. The report records
all rational inputs, equations, package versions and source hashes.

The initial broad-box curvature attempt failed and was retained. A later
mathematically successful run failed only when serializing the long rational
ratio. These failures are recorded under `experiments/output/` and in the
append-only failure log. They are not alternative mathematical conclusions.

## Independently certified disappearance endpoint

**Verified.** For the same rational S,I, the exact disappearance threshold C
is the unique root of four equations in the rational box recorded in
`certificates/unequal-exchange-ray-threshold-v1.json`. It is approximately
0.0391458558744548. The first three equations are the mixed branch's
stationarity equations, and the fourth is (K-I*v)*Tc-B^2=0. The box has
radius 10^-40 in d,f,g,lambda. Exact contraction proves a unique root;
its scale is positive, its biases are strictly inside (++-+,++--), and
its interference is strictly greater than 1/2.

The same scalar small-ratio argument applies over this certificate's penalty
band. For d>=.01, the exact global cover now compares directly with the
axes and excludes every competing stationary shape except one mixed box.
It closes in 3,837 leaves. The reduced Hessian is positive definite on that
box and band. Since a global winner exists and has loss at most I*v, it
must be an axis or the unique stationary non-axis root just constructed.
Both attain I*v, so the comparison is global. At C there are exactly four
configurations: two mixed configurations and two first-feature axes.

Increasing lambda strictly raises the loss of every fixed non-axis
configuration while leaving the axes unchanged. Decreasing lambda from C
makes the certified threshold configuration strictly better than the axes.
Thus this root is exactly disappearance, and above C only the two axes win.
The isolating intervals prove T<C; the approximate separation is
2.031604319e-7. The separate tail certificate below rules out another
transition between the two certified neighborhoods.

At every 0<lambda<C the interference monotonicity theorem now gives t>1/2
for all global winners. The scalar bound rho<25 therefore gives d>1/50.
This is a uniform compact shape restriction for the remaining whole-ray
proof; no small-interference boundary layer is needed on this ray.

Replay `experiments/check_unequal_exchange_ray_threshold.py --input
certificates/unequal-exchange-ray-threshold-v1.json --report <fresh-path>`
with `-X int_max_str_digits=0`. The root generator is bypassed on replay.
The checker rejects a displaced false threshold root and a false Bernstein
sign; the shared cover also underwent the false global-optimum controls in
the independent internal-exchange certificate.

## Complete exchange-to-disappearance tail

**Verified.** `certificates/unequal-exchange-tail-v3.json` joins the entire
gap from the rational left endpoint just below T to a rational right
endpoint above C. The full six-chart global exclusions and local curvature
were rechecked over this enlarged penalty band, closing in 14,649 leaves.
The common stationary branch exists uniquely throughout the band by one
uniform contraction. The mixed branch is covered by 32 adjacent penalty
panels with uniform contractions, each inside its globally isolated convex
box. At shared endpoints both roots belong to that same strictly convex
outer box, so uniqueness identifies the continued branch.

Both branches remain physical. Their interferences satisfy
.580<t_common<.582 and .571<t_mixed<.573 throughout the certified boxes.
Hence the loss difference is strictly increasing over the whole band and
has exactly the already isolated zero T. The mixed loss is strictly
increasing in penalty and reaches the axis value exactly at C. The common
loss is below the axis value at T and therefore also below it to the left.
All possible non-axis global winners are among these two branches.

It follows that the complete sequence on this band is common; common plus
mixed at T; mixed; mixed plus axes at C; axes, with counts 2,4,2,4,2.
The threshold theorem extends the axis-only conclusion to all lambda>C.
No unexamined penalty interval remains between the exchange and disappearance.
The interval toward lambda=0 is not covered by this tail theorem.

Replay `experiments/check_unequal_exchange_tail.py --input
certificates/unequal-exchange-tail-v3.json --checkpoint <fresh-local-path>
--report <fresh-report-path>` with `-X int_max_str_digits=0`. Use a fresh
checkpoint to replay the global comparison from scratch. Existing checkpoints
are tied to exact proof inputs and source hashes; they store the completed
global comparison separately from the continuation checks. Failed broad
continuation boxes and successful subdivision are preserved in the logs.
