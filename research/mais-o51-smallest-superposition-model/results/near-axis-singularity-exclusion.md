# Exclusion of the 425 near-axis singularity boxes

Verification is bound by `certificates/affine-near-axis-completion-v1.json`.
The result concerns positive penalty and the affine-weak chamber, including
its activation interface. It does not complete the model-wide singularity audit.

## Statement and scope

Use q=1-S, d=|w_weak|/|w_strong|, rho=w_strong^2, and
h=1-b_strong/(rho*d), as in `affine-singularity-reduced-proof.md`.
The parameter and configuration domain is 0<q,d,h<1, positive penalty,
and arbitrary positive oriented importance. Both feature orientations are
retained. A singular winner means a global minimizer with singular physical
Hessian; the established C2 interface theorem applies at the affine seam.

Let U be the union of the 425 depth-24 boxes retained by
`affine-singular-trial-multiplier-v1.json` with d<=3/256. No singular
non-axis affine-weak global minimizer belongs to U.

Together with the preceding complete-cube accounting, every still-possible
singular affine global winner is confined to the single conservative box

    255/256 <= q,d < 1,  0 < h <= 1/256.

This remaining box and the other two weak-output chambers are not settled
here. Axis configurations d=0 are not excluded by this theorem.

## Necessary conditions and boundary-factor removal

Every target winner satisfies the reduced fold equation F=0 and one of:
the interior cusp condition X(F)=0, zero interference derivative X(t)=0,
or the activation seam W=0. It also satisfies both exact axis comparisons.
Zero tangents remain represented; no regularity assumption discards them.

At d=0 the importance numerator is 6A, where

    A=4h^2q^2-4h^2q-6hq+8h-3q^2+10q-8.

Writing F(0,q,h)=A*B, the saturated equations are obtained through exact
identities of the form

    M*g-Q*F = d*c*g_next,  c>0,  M in {1,B}.

For F=g=0 and d>0, g_next=0 follows without dividing by M. This removes
boundary-only degeneracies from the cusp test. For an axis inequality g<=0,
the accumulated multiplier is B^k. An even k preserves g_next<=0; an odd k
preserves B*g_next<=0. These statements remain valid at B=0.

An independent identity replay verifies all steps and their inequality
signs and rejects a deliberately false identity. The exact open-face
multiplier cover then excludes 414 boxes. The sign-audited axis comparisons
exclude two more. Their witnesses are replayed without the proposing LP,
using unbounded integers. Every unresolved box is retained in the next stage.

## The final nine boxes

All nine lie in

    0<q<=5/256, 0<d<=3/256, 255/256<=h<1.

Weak feasibility proves d<q there. Indeed, if q<=d, substitute q=d*u
and f=1-h. An exact Bernstein certificate proves W<0 for the full possible
box of d,u,f, contradicting feasibility.

Next, if q^2<=f, set v=sqrt(f), u=q/v and y=d/q. Their ranges are
0<v<=1/16 and 0<u,y<=1. A second exact Bernstein certificate proves that
the first axis-gap numerator is strictly positive, contradicting global
optimality. Hence 0<f<q^2. All closed upper faces are checked explicitly.

The transformation

    d=q*y, h=1-q^2*z, 0<q<=5/256, 0<y,z<1

therefore covers every remaining target. Only positive coordinate powers
are divided out. The transformed fold and saturated cusp have limits

    F0=648(256z^2-128yz+28y-136z+13),
    G0=-71663616(32z-7).

Their limiting equations are incompatible: G0=0 gives z=7/32 and F0=-2916.
The finite-q proof uses the full transformed polynomials, not this limit.
It certifies disjunctions of nonzero necessary equations or violated axis
comparisons on a finite Bernstein subdivision:

| Necessary singularity case | Verified leaves | Unresolved leaves |
| --- | ---: | ---: |
| Interior cusp | 10 | 0 |
| Zero interference derivative | 1 | 0 |
| Activation seam | 30 | 0 |

An independent Horner construction checks every polynomial substitution.
A separate full traversal checks the 41 leaves, coverage, and all signs.
Missing leaves and reversed exclusion signs are rejected. Thus all nine
original boxes are excluded, without a limiting or genericity assumption.

## Candidate degeneracy and audit correction

The isolated axis-tangent resultant candidate near q=0.91843159175 has a
physical limiting bias near h=0.58148569908. It does not evade the completed
global exclusions. The corrected v2 certificate also excludes a rational
neighborhood by comparison with the axis optimum.

The first candidate-comparison certificate is invalid and must not be used.
The independent audit caught an integer-versus-rational polynomial-domain
comparison that miscounted an odd multiplier power. The original artifact
is retained with `affine-axis-candidate-exclusion-v1-invalidated.json`.
The corrected v2 construction and sign replay replace it. This defect did
not affect the cusp equation identities or the earlier 22,359 exclusions.

## Final accounting and reproduction

The completion checker verifies the exact disjoint accounting

    425 = 414 + 2 + 9,

checks that all nine boxes lie inside the proved sparse bounds, and binds
the independent replay certificates by hashes. It rejects an omitted
remainder and an out-of-chart box. The original one-box dense corner stays
explicitly unresolved.

The focused checkers are:

    python experiments/replay_affine_axis_saturation.py
    python experiments/replay_affine_near_axis.py cusp
    python experiments/replay_affine_near_axis.py gaps
    python experiments/replay_affine_sparse_bounds.py
    python experiments/replay_affine_sparse_chart.py
    python experiments/assemble_affine_near_axis_completion.py

The paths are relative to this problem folder. Use the repository interpreter
without `-O`. Checkers deliberately refuse to overwrite existing certificates.
For a read-only replay, import a checker with `experiments` on `sys.path` and
call its `run()` function. For `replay_affine_near_axis`, set `MODE` to `cusp`
or `gaps` before the call. For example, from the problem folder:

    python -c "import sys; sys.path.insert(0,'experiments'); import replay_affine_near_axis as r; r.MODE='gaps'; print(r.run())"

Instrumented run logs and failed attempts are retained locally.
