# Complete affine-weak singular-winner exclusion

**Verified, with independent exact replay.** For 0<S<1, positive importance
and positive penalty, no non-axis global minimizer in the ordered affine-weak
chamber, including its activation seam, has a singular physical Hessian.
Both feature orientations are included. This theorem does not settle the
common/common or mixed-weak chambers.

Use q=1-S, the weight-magnitude ratio d, and h=1-b_strong/(rho*d) from
`affine-singularity-reduced-proof.md`. The preceding cube accounting and
`near-axis-singularity-exclusion.md` leave only

    255/256<=q,d<1, 0<h<=1/256.

Let F be the reduced fold polynomial and P the sign-normalized penalty
numerator in `replay_affine_singular_cover.expected`. Only strictly positive
factors were removed in that normalization. Every singular global winner
satisfies F=0 and P<0. Define

    H=P+(1/72+(1-d)/64)*F.

Thus H<0 at every proposed remaining winner. Put (s,r,t)=(1-q,1-d,h).
The exact polynomial H has no constant or linear terms there. Its quadratic
term is

    81*(t-s-r/2)^2 + 135*s^2 + 108*s*r + 81*r^2/4.

The proof controls the full polynomial, not just this expansion. Choose a
largest coordinate u of (s,r,t), and write the other two as u*v,u*w.
Then 0<u<=1/256 and 0<=v,w<=1. For each of the three choices, H/u^2 is
a polynomial. Every Bernstein coefficient of this polynomial on the closed
box [0,1/256] x [0,1]^2 is strictly positive. Consequently H>0 throughout
the remaining original box, contradicting H<0.

The independent checker reconstructs H from the stationary map, verifies
all three substitutions directly, checks the complete closed boxes, and
rejects the reversed inequalities. No subdivision, genericity assumption,
asymptotic remainder, or numerical root is used for this final corner.

Evidence:

- `experiments/output/affine-endpoint-exclusion-v1.json`
- `certificates/affine-near-axis-completion-v1.json`
- `certificates/affine-singularity-exclusion-complete-v1.json`

Reproduce the last check without overwriting evidence from the problem folder:

    python -c "import sys; sys.path.insert(0,'experiments'); import replay_affine_endpoint as r; print(r.run())"

Use the repository interpreter without `-O`. The continuum implication is
local to this chamber: the general C2/nonnull-secant argument excludes a
positive-dimensional minimizing family passing through its non-axis winners.
It does not yet exclude families contained in the remaining chambers.
