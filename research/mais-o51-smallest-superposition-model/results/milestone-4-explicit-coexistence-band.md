# Threshold coexistence from S = 0.5017 to the sparse limit

**Verified theorem (2026-12-01).** Fix equal importance and any sparsity
$5017/10000\le S<1$. At the global disappearance threshold the four optimal
axes and at least one non-axis orbit attain the same minimum. For each such
fixed $S$ there are $\delta,\eta>0$ such that every non-axis global minimizer
with $\lambda_c-\eta<\lambda\le\lambda_c$ has $|w_1w_2|\ge\delta$.
The constants may depend on $S$. The witness below need not be an optimizer.

## Limiting loss at the axis

Write $q=1-S$, $\mu=q/2$, $v=q/3-\mu^2$. Each independent input is zero
with probability $S$ and otherwise uniform on $[0,1]$. Write $E$ for the sum
of the two reconstruction losses and $J=E+2\lambda t^2$ for the objective,
where $t=|w_1w_2|$. An axis attains $v$.

Consider a sequence of non-axis global minimizers with $t\to0$ and bounded
positive regularizations converging to the threshold. Use feature swap to set
$a=\max_i w_i^2$, $c=t^2/a$, and pass to a fixed interference sign $e$.
The compact optimizer bounds in directive-foundations-2026-11-28.md and
continuity give a limiting axis optimizer. The axis classification forces
$a\to1$, $b_1\to0$, $b_2\to\mu$. Hence the second output eventually stays
active for every input. Bias optimality gives its loss exactly
$v((1-c)^2+t^2)$, by centering the affine residual. Since $J\le v$, the
first loss is $O(t^2)$. On the event $Y=0$ and $1/2<X<1$, the first
output also stays active. Its loss contribution is
$Sq\int_{1/2}^1 ((a-1)x+b_1)^2 dx$. This is a positive definite quadratic
form in $(a-1,b_1)$ because a linear polynomial vanishing on the interval
has both coefficients zero. Thus $k=(a-1)/t$ and $h=b_1/t$ are bounded for
fixed $S<1$; take a subsequence with limits denoted by the same letters.

On $X=x>0$, the first output is eventually active pointwise and its scaled
squared error tends to $(kx+eY+h)^2$. The ReLU Lipschitz inequality bounds
that scaled error uniformly by a constant on bounded slopes, so integration
commutes with this limit. At the atom $X=0$ the limiting scaled squared error
is $(h+eY)_+^2$. The second loss contributes $-v$ after subtracting $v$
and dividing by $t^2$. Completing the square in $k$ gives
$$
\lim (E-v)/t^2
=\tfrac q3 [k+\tfrac32(h+e\mu)]^2+D_e(S,h),\qquad
D_e=q\big[v+(h+e\mu)^2/4\big]+S\mathbb E[(h+eY)_+^2]-v.
$$
For $h\le-1$ the positive part vanishes and moving toward $-1$ decreases
the squared term. For $h\ge1$ both terms are nondecreasing. Thus the minimum
in $h$ occurs in $[-1,1]$. Also $D_e\ge-Sv$ for every real $h$.

## Two feasible comparisons

Take squared weights $a=c=r=639/1000$, interference $-r$, and equal biases.
On $[5017/10000,4/5]$ take $b=0.18524-0.54(S-1/2)$, with decimals exact.
On $[4/5,1)$ take $b=0$. Either witness works at $4/5$. For its
unregularized loss $E_w$, put $W=(v-E_w)/(2r^2)$. By direct comparison with
the axes, $\lambda_c\ge W$. The checker certifies
$$ W>0,\qquad D_e(S,h)+2W>0\quad(e=\pm1,\ h\in\mathbb R). $$

It computes $E_w$ both from the chamber formula and by direct integration
over the input atoms and the unit square, where the change of variable
$u=x-y$ splits the active set at $u=-b/r,0,1$. On the first interval it
integrates the positive part in $D_e$ exactly, using the two closed bias
intervals $[-1,0]$ and $[0,1]$. Strictly positive rational Bernstein
coefficients on respectively 1, 15, 3 and 1 leaves certify the four
sign/interval cases in the order printed by the checker. On the second
interval it certifies $(2W-Sv)/q>0$ after symbolic cancellation on the
closed interval $[4/5,1]$. Use $q>0$ to transfer this bound back to the
objective only for $S<1$. A separate check proves positivity of $W$ on
each interval, after the same rescaling on the second.

## Global consequence and narrowed boundary

Along the hypothetical sequence $J\le v$ requires the limiting scaled
reconstruction difference plus $2\lambda_c$ to be nonpositive. The two
strict bounds above contradict this for either sign. Failure of the stated
$\delta,\eta$ property would produce exactly such a sequence. At regularizations
increasing to $\lambda_c$ from below, global minimizers exist and beat the
axes by the threshold characterization in regularization-geometry.md. Their
compactness and separation from $t=0$ give a non-axis limiting minimizer
at equality. The axes attain the same value there by continuity of the
optimal value.

The earlier half-slice stability theorem gives an axis-only interval around
$1/2$. All finitely many strict polynomial tests at $5017/10000$ persist
under a sufficiently small downward shift of the left endpoint, since
Bernstein coefficients on the same subdivision tree depend continuously on
the endpoints. The witness stays in its chamber there. Hence at least one
boundary in sparsity between axis-only disappearance and threshold coexistence
lies in $(1/2,5017/10000)$. Its uniqueness, its exact position, and the
identity and multiplicity of coexisting non-axis orbits throughout the band
are unverified.

Replay from the problem directory with
`python experiments/check_equal_importance_coexistence_band.py`.
Checked with Python 3.13.4 and SymPy 1.14.0. All comparisons are rational.
At $S=1/2$ the checker also verifies that the claimed witness separation fails
at $e=-1$, $h=81/1000$, providing a negative control.
