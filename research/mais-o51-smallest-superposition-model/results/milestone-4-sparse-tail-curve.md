# Equal-importance minimizers on the last sparse interval

**Verified, computer-assisted.** Fix equal importance and \(9/10\le S<1\). There is precisely one symmetry exchange \(0<T(S)<\lambda_c(S,1)\). The configuration counts, in order of increasing positive penalty, are \(2,6,4,8,4\). The unequal orbit has strong chamber \(\mathtt{++-+}\) and weak chamber \(\mathtt{++--}\). The proof below covers every \(q=1-S\) in \((0,1/10]\).

## Bounds for the two coordinate charts

Write \(a>c=ad^2\) for the ordered squared weights, \(t=ad\) for interference magnitude, and \(b_s,b_w\) for the optimal biases. The sign, positive-bias, common-chamber and fully active exclusions leave only the stated mixed chamber for unequal winners. See [the upper-ray proof](milestone-4-upper-rays.md), [bias positivity](opposite-global-bias-positivity.md) and [sign exclusion](milestone-4-sign-exclusion.md). Define \(Y=b_s/(aqd^2)\) and \(Z=b_w/(aq)\). The weak chamber requires \(qZ\le d(1-d)\).

Bias stationarity bounds expected prediction by \(q/2\). The event where the interfering input vanishes gives \(a\le1/S\), and the double atom bounds each bias by \(q/(2S^2)\). The scalar loss bounds imply \(a\ge1-1/\sqrt2\) at any point competitive with an axis, since otherwise both squared signal deficiencies exceed \(1/2\). For \(d\ge1/4\) this gives \(Y<35,\ Z<2.2\).

We also have \(c<3/4\). Otherwise join \((\log a,b_s)\) to \((\log c,b_w)\) by a line segment at fixed interference. Write \(\alpha\) for the signal and \(k=\log\alpha\). Throughout the segment \(\alpha,t\ge3/4\) and the bias is positive. For the scalar loss \(F\), the half bias curvature is at least \(S-q^2/(2t)\) and \(|F_{kb}|/(2\alpha)\le q/2\) by the secant bounds in the upper-ray proof. Direct differentiation gives
\[
 F_{kk}/(2\alpha^2)\ \ge\
 q\left[S(2-1/\alpha)/3-q/(4t)-q/(3\alpha)\right].
\]
The single-input event contributes at least \(Sq(2-1/\alpha)/3\). On the continuous interfering event the moving activation boundary costs at most \(q E[X^3]/t=q^2/(4t)\), and the residual term costs at most \(qE[X^2]/\alpha=q^2/(3\alpha)\). These bounds, also valid one-sidedly at interfaces, imply positive definiteness throughout the segment. The endpoint gradients must differ because the endpoints are distinct. Bias stationarity makes their bias derivatives zero, and weight-ratio stationarity at fixed \(t\) equates their log-signal derivatives, a contradiction. The opposite-sign stationary bias bound for a deficient signal gives \(b_w\ge q(1-c)/2\). Hence \(Z>S/8\) and \(q/(1-d)<9\).

For \(d\le1/4\), the scalar bounds imply \(a>3/5\) since \(c\le1/(16S)\). The weak bias bounds \(q(1-c)/2\le b_w\le ad(1-d)\) give \(q/d<5/2\). Also \(Z<1.1\). For the strong output let \(h(x)\) be the scalar half bias gradient at intercept \(x\) before averaging over interference. On \([-t,0)\) its derivative is at most \(q\) by the scalar residual formula, and for positive intercept its derivative is one. Thus \(h(b)-h(b-ty)\le b+qt\) for \(0\le y\le1\). Using \(h(b)=b+(a-1)q/2\) at \(b=b_s>0\), stationarity gives \(Sb\le(1-a)q/2+q^2t\). If \(a<1\), the strong signal derivative divided by \(2q\) is at most \(-S(1-a)/3+b/2\) by keeping the negative single-input term and dropping the other negative terms. The corresponding weak derivative is at least \(-1/3\) since prediction is nonnegative. Ratio stationarity equates the former to \(d^2\) times the latter. Combining gives
\[
 S(1-a)\le3b/2+d^2,\qquad
 Y\le [1/(2Sa)+q/d]/[S-3q/(4S)]<8 .
\]
If \(a\ge1\), the strong bias inequality alone gives \(Y\le q/(Sd)<8\).

## A single stationary curve and a strict ordering at ties

Use \(w=q/d\) below \(d=1/4\), and \(w=q/(1-d)\) above it. Substitute in the two shape equations \(E=K=0\) of check_sparse_stationary_orbit.py and divide out the positive endpoint factors. The upper chart adds \(wZE\) to the second equation before its final division. Both charts describe the same physical roots at their shared section. Exact Bernstein exclusions place the roots of interest strictly inside \(0.30<Y<1.05,\ 0.34<Z<0.67\). These exclusions apply to every physical root in the bounding rectangles above. On the upper chart the weak chamber inequality now gives \(w<3\).

In both charts the shape Jacobian with column order \(Z,Y\) has positive determinant. Along increasing \(d\), the derivative of the weak chamber slack at zero is positive on the lower chart and negative on the upper chart. A root continued toward \(d=1/4\) therefore cannot leave through the weak interface or the sides of the localized bias rectangle. The upper bounds on \(w\) cannot intervene since \(w\) decreases toward the shared section. Strong chamber feasibility is automatic there and along this continuation since the strong normalized bias fraction \(qdY<1\). At the section the ordered Jacobian has positive diagonal entries and determinant throughout the localized rectangle. The rectangle injectivity argument of the upper-ray proof gives at most one root there. Compact continuation and local invertibility thus place all unequal winners on one graph over \(d\).

For a symmetric competitor write \(h=qH\) for its bias divided by its squared weight. The preceding axis and bias bounds give \(0\le H<2.2\). When \(d\le1/4\), its interference is at least \(1-1/\sqrt2>1/(4S)\ge t\). On the upper chart impose its symmetric scale equation at the unequal point's penalty. Modulo the three equations the interference-order numerator is \((1-d)^2\) times the reduced polynomial in sparse_upper_corner.py, up to positive factors. Its limiting value on the stationary face is one. On three closed panels the checker certifies positivity. Thus the symmetric orbit has strictly larger interference at every possible tie.

## Penalty folds

Let \(L\) be the stationary penalty and let a dot denote differentiation along the fixed-\(q\) curve with \(\dot d=d\) on the lower chart and \(\dot d=1-d\) on the upper chart. Accordingly \(\dot w=-w\) and \(+w\), respectively. The exact substitutions use \(t=dN/D\) and \(L=U/(2Nd^2)\) from the original shape system. Put \(L/q=1/3+wM\). Polynomial division modulo the two shape equations gives the following **exact** forms with rational remainders \(R_t,R\) evaluated on the graph:

| Chart | \(t\) | \(M\) |
|---|---|---|
| Lower | \(dR_t\) | \(-w^2/48+d m_1(w)+d^2R\), where \(m_1=-3/4+w/12-w^4/128\) |
| Upper, \(x=1-d\) | \(1/2+15q/32+x^2R_t\) | \(-25x/24+x^2R\) |

The generator checks the endpoint coefficient identities exactly. In particular, these representations can be differentiated along the implicit stationary curve. On the lower chart the sign of \(\dot L\) is that of
\[
 w^2/16-dw m_1'(w)+d^2(R+\dot R).
\]
Divide by \(d^2\) for \(w\le d\), or by \(w^2\) for \(d\le w\). The ratio of the smaller to the larger coordinate belongs to \([0,1]\) in each case. On the upper chart the sign is that of \(\dot R-R\). All divisors are positive in the physical domain. At a zero of the normalized slope, the sign of its derivative is the sign of the second derivative of \(L\).

The interval checker differentiates both shape equations once and twice to enclose the first and second bias derivatives. Each accepted box either misses the physical domain or its shape roots, or proves all of the following on the remaining roots:

1. \(L/q>0\) and \(\dot t>0\).
2. The normalized penalty slope has strict sign, or its derivative is strictly negative with \(d<0.599\), or strictly positive with \(d>0.601\).

It follows that every fold at smaller ratio is a strict maximum and every fold at larger ratio a strict minimum, with every maximum preceding every minimum. Two maxima require an intervening minimum, and two minima an intervening maximum. Thus there is at most one decreasing portion. At imposed penalty \(\lambda\), the derivative of the physical objective along the graph is \(4t\dot t(\lambda-L)\). An increasing portion yields a local maximum when matched to \(\lambda\), and at a fold the objective derivative has the same sign on both sides. The chamber interface already belongs to the excluded common chamber. Therefore at most one unequal orbit can win at any penalty. Wherever it wins it extends locally along the decreasing portion.

For fixed positive \(q\), the ratio of any potential unequal winner is bounded away from both zero and one by the two chart bounds. Positivity of the stationary penalty on the compact localized root set therefore forces an initial symmetric phase. At disappearance the previously proved threshold theorem gives an unequal co-winner and excludes a symmetric one. Below disappearance optimal interference is at least that of this non-axis co-winner by penalty monotonicity. Thus compactness gives an unequal phase immediately below the threshold. At any interior change of type both orbits attain. Their loss derivatives are twice their squared interferences; the ordering at ties makes every exchange go from symmetric to unequal as penalty increases. Exactly one occurs. At disappearance one unequal orbit ties the four axes. Above it only the four axes remain. This proves the stated multiplicities.

## Independent replay

From the experiments directory use Python with SymPy, python-flint, NumPy and SciPy. The reference run used Python 3.13.4, SymPy 1.14.0, python-flint 0.9.0, NumPy 2.5.5 and SciPy 1.18.1. For the fold cover use a C++17 compiler supporting IEEE binary64 with round-to-nearest, ordinary gradual underflow, and the flags shown. The C++ checker encloses each elementary arithmetic result using outward nextafter steps. Coefficients are rational numbers enclosed by hexadecimal binary64 endpoints. A positive test must cover each box by subdivision or strict inequalities. A search limit throws an error.

~~~sh
python check_opposite_global_bias_sign.py
python check_sparse_affine_exclusion.py
python check_sparse_common_limit.py
python check_sparse_middle_rays.py
python check_sparse_tail_family.py
python sparse_flow_polynomials.py flow-input.txt
g++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off check_sparse_flow.cpp -o check_sparse_flow
./check_sparse_flow flow-input.txt
~~~

The fold cover accepts 12 and 339 leaves on the two lower charts and 40,285 leaves on the upper chart. The unrounded polynomial generator's reference output file has SHA-256 **26afe0e850059f2ccf604e62b4d72d5eeddb1a5fb8263ecc2e4a7876c3932feb** on Windows (text line endings can differ). The Python checker independently proves existence of a physical control root at \(d=1/8,q=1/128\) by strict opposite face signs. On that point the C++ checker must accept the true test and reject its reversed interference sign.
