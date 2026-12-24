# Unequal continuation of the zero-penalty activation boundary

**Verified local theorem, using the explicit reused-cover audit in
`milestone-6-zero-penalty-boundary-audit.md`; final independent audit pending.**
There is a neighborhood of (S1,1,0), with S1 in (.26639,.26641), in which
all physical parameters I<1, lambda>=0 have one global non-axis sign
orbit, with feature 1 stronger. There are exactly two configurations.
The neighborhood size is not quantified. This is a local boundary join,
not an exhaustive unequal-domain theorem.

There is a unique analytic activation surface lambda=A(S,I), with
A(S1,1)=0 and A_S>0 locally. It meets lambda=0 on a unique analytic
curve S=Y(I), Y(1)=S1. The winning chambers are (++-+,++-+) when
lambda<A(S,I), and (++-+,++++) when lambda>A(S,I). At equality the
weak corner is zero; both descriptions are the same orbit, counted once.
The strict axis gap persists throughout this neighborhood.

Consequently, when S<Y(I), all sufficiently small nonnegative penalties
have the affine weak output. When S>Y(I), the local activation penalty
is positive: the common chamber wins below it and the affine weak chamber
above it. At S=Y(I) the interface occurs at zero, and every sufficiently
small positive penalty has the affine weak output. There is no internal
orbit exchange or continuous family in this neighborhood.

## Proof and root selection

The zero-penalty audit exhausts the equal-importance seed minimizers by
the asymmetric orbit and its feature swap. The seed certificate
`unequal-zero-activation-seed-v1.json` contracts the three common-chart
stationarity equations at g=1,I=1,lambda=0 to a unique rational box in
(d,f,S). Its radius is 10^-40. It proves 0<d,f<1, the S1 bracket,
positive scale, a strict axis gap, and positive full reduced shape Hessian.
It rejects a displaced false seed. The scale curvature is positive as
well. The physical objective has matching second derivatives across this
activation interface because the crossing input corner carries no atom.
Thus the stationary minimum continues uniquely as a C1 branch, analytic
on each chamber side. Strict local convexity excludes additional nearby
roots or local continuous families.

The exact equal-importance interface tangent has positive Jacobian and
A_S>0. The underlying interface equations and the nondegenerate seed
therefore give an analytic activation surface in (S,I,lambda) by the
implicit function theorem. Its zero slice gives Y(I). The established
equal-importance crossing direction, together with nonsingularity and
continuity, fixes the chamber inequalities stated above. Equivalently,
select the stationary common-chart root near the seed, impose g=1,
and solve for lambda; impose lambda=0 to select Y. Clear only positive
scale and chamber denominators.

The seed also proves R2-R1>0 for the orientation with feature 1 stronger.
For I=1-epsilon, the value difference between the two feature-swapped
continued minima equals -epsilon*(R2-R1)+O(epsilon^2) at the seed.
More generally it factors by epsilon, because it vanishes at I=1 for
every nearby S,lambda; its remaining factor stays strictly negative.
Thus only the feature-1-strong branch survives for I<1. Compactness and
the complete seed minimizer set exclude all remote competitors uniformly
after shrinking the neighborhood. This proves global selection, not only
stationary continuation. Simultaneous weight reversal supplies the two
configurations.

In the common chart select rho=B/T>0 and reconstruct
(w1,w2)=(sqrt(rho),-d*sqrt(rho)),
(b1,b2)=(rho*d*f,rho*d*(1-d+d*g)). In the affine-weak chart use
b2=mu*(1-rho*d^2+rho*d), and the same strong bias formula.
The exact minimum is K-B^2/T with the corresponding chart moments;
include simultaneous weight reversal. There is no axis co-winner here.

The additional requirement beyond the local seed is precisely the global
zero-penalty exhaustion audit cited above. A final audit must replay or
otherwise independently validate its inherited covers; numerical
continuation alone is not an alternative proof of that requirement.
The direct U=0 localization replay has passed near both S1 and S2;
the S1 seed's fresh stored-input replay matches its report exactly.

For I>1, the dual local activation penalty is I*A(S,1/I); its zero
curve is S=Y(1/I). Exchange the original feature labels and multiply
the selected minimum loss by I. Counts do not change. The unequal count
two limits to the equal-importance count four because the other feature
orientation regains the same value at I=1.
