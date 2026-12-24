# Unequal-importance unfolding of the upper exchange

**Verified local analytic consequence of the cited equal-importance results,
with a new exact orientation certificate; neighborhood sizes unquantified.**
This is a local exchange theorem, not a complete unequal-importance ray or
the full normalized-domain classification.

## Feature orientation

For any fixed physical configuration let R1,R2 denote its two unweighted
feature losses, including optimal biases, and t=|w1*w2|. Its objective is
R1+I*R2+2*lambda*t^2. Swapping features gives R2+I*R1+2*lambda*t^2.
Their difference is (1-I)(R1-R2). Consequently every global winner at I<1
satisfies R1<=R2; strict inequality excludes its feature-swapped configuration.
This statement alone does not identify the larger weight magnitude.

For the mixed-chamber asymmetric threshold branch in the equal-importance
strip 0.76338<=S<=0.76339, the new certificate proves the stronger statement
R_weak>R_strong throughout its existing rational root box. Write A,B for
the strong output's normalized moment coefficients and C,E for the weak
output's coefficients. At its axis tie rho=(2q/3-v)/(B+E), and

    R_weak-R_strong = rho^2*(C-A)-2*rho*(E-B).

After rational cancellation, multiplying numerator by denominator preserves
the sign wherever defined. The exact Bernstein polynomial is strictly
positive on the entire box in one leaf. The checker also rejects the
reversed sign. Positivity proves the cleared denominator is nonzero there.
The witness, box and software hashes are recorded in
`certificates/unequal-exchange-orientation-v1.json`.

Let V+ and V- be the optimized losses of the analytic continuations with
feature 1 respectively stronger and weaker. Stationarity and the envelope
identity imply, at I=1,

    partial_I(V+-V-) = R_weak-R_strong > 0.

The two losses agree at I=1 for all nearby S,lambda by feature symmetry.
Their difference therefore factors as (I-1)*H(S,I,lambda), with H positive
in a sufficiently small neighborhood of the upper triple point. Thus V+<V-
for I<1 there. The unfavored asymmetric orientation is strictly excluded.

The continued common branch also has feature 1 stronger. To see the sign,
use squared signals a=t*exp(z), c=t*exp(-z), and biases t*(h+k), t*(h-k).
At I=1 its symmetric root has z=k=0. Feature swap sends (z,k) to (-z,-k),
so the Hessian has no mixed entries between (z,k) and the symmetric
coordinates (t,h). Let H be its positive-definite antisymmetric block.
Writing R_alpha for the single-feature signal derivative, the I derivative
of the antisymmetric gradient is (-t*R_alpha,0); bias stationarity removes
the second component. Thus z_I=t*R_alpha*(H^-1)[0,0].

At the symmetric axis tie, if M is the normalized second moment,
t=(2q/3-v)/M_alpha and R_alpha=t*M_alpha-M_alphaalpha.
`check_unequal_common_orientation.py` proves
R_alpha=2q/3-v-M_alphaalpha<0 on the existing symmetric bias box and sparsity
strip, and rejects the reversed sign. Hence z_I<0. Continuity preserves this
strict sign near the triple point; since z(S,1,lambda)=0 on the symmetric
branch, I<1 gives z>0 and therefore a>c. This establishes the original
feature labels on both continued branches.

## A genuine internal exchange survives

The dependencies are `milestone-4-sparse-exchange.md` (local exhaustion,
positive-definite reduced Hessians, analytic branches and ordered slopes)
and its `check_sparse_exchange_slopes.py` certificate. At the triple point
the common-chamber branch has 0.579<t_s<0.582, and the mixed-chamber branch
has 0.571<t_a<0.573. Both biases are interior, and both full Hessians after
restoring the optimized scale are positive definite. These strict facts
persist under small changes of S,I,lambda. Work in physical coordinates or
extend the common chart through d=1; an ordered-coordinate boundary is not
a physical boundary.

Choose any Sbar>SB sufficiently close to SB that the established
equal-importance local exchange T(Sbar) is strictly below disappearance and
all three continued sign orbits lie within the preceding neighborhoods.
At (Sbar,1,T(Sbar)) the only global non-axis sign orbits are the
common-chamber orbit and the two feature orientations of the mixed orbit.
The axes have a strictly larger loss.

Local exhaustion persists: uniform coercive bounds keep all configurations
with competitive objective in a compact set; a sequence of new minimizers
under parameters tending to this base point would converge to a base-point
minimizer. Inside the three disjoint neighborhoods, positive-definite
Hessians and the implicit function theorem give unique stationary branches.
Thus all nearby global winners are among those branches. The axis gap is
strict and persists. This argument also excludes activation interfaces,
which are separated from the base-point roots by strict chamber margins.

For I<1 the orientation calculation removes V-. Write Vs for the continued
common branch and Va=V+ for the remaining mixed branch. At their equality,

    partial_lambda(Vs-Va) = 2*(t_s^2-t_a^2) > 0.

The implicit function theorem gives a unique local analytic surface
lambda=T(S,I) solving Vs=Va, continuing the equal-importance exchange.
After shrinking the neighborhood, the lambda derivative remains positive
throughout, so there is only one equality in this neighborhood. Its value
is positive and strictly below disappearance because the strict axis gap
persists at equality.

For I<1, immediately below this surface the common branch is the only
global sign orbit; on the surface both retained orbits are global; and
immediately above it the mixed branch is the only global sign orbit.
Restoring common sign symmetry gives respectively 2, 4 and 2 configurations.
The mixed branch has feature 1 stronger and chambers (++-+,++--) in original
feature order. The common branch also has feature 1 stronger and both
chambers ++-+.
No continuous family is present in this local neighborhood because each
stationary root is isolated with a positive-definite Hessian.

These statements show that genuine unequal-importance internal orbit
exchanges **exist**, and give their local uniqueness and direction. They
do not yet give an explicit rational (S,I) ray, a quantitative neighborhood,
the complete ray outside this neighborhood, or an activation-transition ray.

## Local join to disappearance and equal importance

There is also a unique local continuation S=B(I) of the upper triple-point
sparsity, with B(1)=SB. On this curve the internal exchange meets
disappearance. This is a local analytic statement; no rational neighborhood
radius is asserted here.

Let Qs(S,I) and Qa(S,I) be the axis-tie penalties of the two retained analytic
branches, solving Vs=I*v and Va=I*v. Their lambda derivatives are strictly
positive, so these roots are analytic by the implicit function theorem.
At (SB,1), the certified S derivative of Qa-Qs is strictly positive, as
proved in the equal-importance upper threshold-exchange certificate.
Consequently Qa-Qs=0 uniquely defines S=B(I) near that point, and
sign(Qa-Qs)=sign(S-B(I)) after shrinking the neighborhood.

The equal-importance triple-point exhaustion includes strict exclusion of
small-interference non-axis competitors. Its strict bounds persist under
small importance perturbations. All nearby global winners are therefore
among the continued common orbit, the two mixed orientations and the axes.
For I<1, the orientation comparison removes the unfavored mixed orbit, and
the first-feature axes have value I*v strictly below the other axes' value v.
Thus the minimum of Vs,Va,I*v exhausts all nearby global possibilities.

The strict slope order ms=partial_lambda Vs>ma=partial_lambda Va>0 implies
the following exact local transition ordering:

* If S>B(I), then T<Qs<Qa. The exchange T is below disappearance C=Qa.
  Near these surfaces the winning sequence is common orbit; both non-axis
  orbits at T; mixed orbit; mixed orbit and axes at C; axes. Counts are
  2,4,2,4,2. The common branch's tie with axes at Qs is nonglobal.
* If S<B(I), then Qa<Qs<T. Disappearance is C=Qs. Locally the common orbit
  wins below C, it coexists with the axes at C, and only axes win above C,
  with counts 2,4,2. The continued non-axis equality at T lies above
  disappearance and is not a global transition. No internal exchange occurs
  in this local neighborhood.
* If S=B(I), then T=Qs=Qa=C. Both non-axis orbits and the first-feature axes
  coexist, giving six configurations. Locally the common orbit wins below
  this point and the axes win above it. These counts are 2,6,2.

For example, if Qa>Qs, at lambda=Qs the mixed branch is strictly below the
axis value, so Vs-Va>0 there; the unique transverse equality must lie below
Qs. The other ordering follows by evaluating at Qs when Qa<Qs. Each branch
increases strictly through its own axis tie. These signs establish all
claims without inferring ordering from numerical plots.

The mixed phase opens linearly at the meeting curve. At fixed I, differentiating
the two axis-tie equations and Vs=Va at S=B(I) gives

    partial_S(Qa-T) = ms*(partial_S Qa-partial_S Qs)/(ms-ma) > 0.

The positivity persists near (SB,1) by the certified strict inequalities at
the base point. The surface equations, together with the unique continued
stationary branches, distinguish a genuine global exchange from its
nonglobal analytic continuation above disappearance.

As I tends to one these retained branches converge to the previously
classified symmetric and asymmetric branches. At I=1 the swapped mixed
orbit and second-feature axes regain equality, producing the known
six-way internal exchange and ten-way triple point. Their absence from
the I<1 winner set follows from strict loss comparisons, not a failure to
include limiting configurations.

All ordering statements in this section are local near the upper triple
point. In particular they do not exclude a remote exchange at a smaller
penalty on one of the same rays, nor describe joins to participation.

## Exact branch equations and outstanding certification

In each retained chart put T=A+2*lambda*d^2 and F=K-B^2/T. The branch is the
unique local root of 2*B_x*T-B*T_x=0 for x=d,f,g, selected by its isolated
continuation box. Its scale is rho=B/T, with positive T and B. The exchange
equation between the two branches is, with subscripts denoting their roots,

    (Ks-Ka)*Ts*Ta - Bs^2*Ta + Ba^2*Ts = 0.

No root outside the continuation boxes is included by this local rule.
Converting the existential neighborhoods into rational parameter and
penalty boxes, recording exact box predicates, and extending global exclusions along a complete
chosen unequal ray are the next certificate obligations. They remain open.
