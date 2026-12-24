# Exact event-root transport into the inverse stationary selector

Date: 2026-12-06. Status: **verified exact computational identities and root
certificates, conditional on the explicitly cited existing global-exclusion
theorems for the global multiplicities**. This is not an independent replay
of the unrestricted point or ray selector.

## Statement

The isolated activation event at `S=3/10, I=99999/100000` and the isolated
internal exchange at `S=76339/100000, I=99999999/100000000` are represented
exactly by the inverse stationary systems used in the new point backend.
The former is one sign orbit, owned by the affine weak chamber at the seam;
the latter consists of two distinct sign orbits with equal objective value.
The certificate is `certificates/inverse-event-transport-v2.json`.

The source certificates are `unequal-activation-transition-v2.json` and
`unequal-internal-exchange-v4.json`. The new checker verifies every source
hash recorded in both certificates. It does not substitute a decimal
approximation for their algebraic event parameters.

## Equivalence with original stationarity

Use the components and notation of `exact-algorithmic-classification.md`.
Let `B=B1+w*B2`, `T=A1+w*A2+2*L*d^2` and
`J=K-2*rho*B+rho^2*T`. Direct symbolic identities give

```
J_f = rho*d*(rho*D-N)
J_g = w*rho*bias_shape_g*(rho*D2-N2)
rho*J_rho-d*J_d
  = rho*((rho*M1_a-2*B1_a)-w*d^2*(rho*M2_a-2*B2_a))
    + w*rho*d^2*k*(rho*D2-N2).
```

Here `bias_shape_g=d*(1-d)` in the mixed chamber, `d^2` in the common
chamber; the weak affine bias has already been eliminated. The scalar
variable `rho` is called `r` in the checker. The identities are checked
directly against the model's moment polynomials in all three chambers.

The inverse equations are

```
E=N*D2-D*N2=0                     (finite weak chambers)
Us-w*d^2*Uw=0
2*N*d^2*L-D*B+N*(A1+w*A2)=0.
```

With `rho=N/D`, `D,N>0`, the bias derivatives vanish. The last equation
gives `J_rho=0`. The radial identity and the importance equation then give
`J_d=0` since `d>0`. Thus every retained inverse root reconstructs an
original stationary configuration. This argument uses the actual equations
and does not infer equivalence from the proximity of numerical roots.
Scale stationarity also gives `rho=B/T`; positivity of the physical
quadratic moment plus positive penalty gives `T>0`. Consequently the inverse
value `K-N*B/D` agrees with the original reduced value `K-B^2/T`.

## Activation seam

Put `mu=(1-S)/2` and define

```
W=mu*(D-N*d^2+N*d)-N*d.
```

For the weak common chamber at `g=1`, the checker proves exactly

```
E_common = -2*W
Uw_common-Uw_affine = -2*mu*W.
```

It constructs and contracts the three-equation affine system consisting of
the inverse importance equation, inverse penalty equation and `W=0` in
`(d,f,L)`. The rational cube is the original event cube of radius `10^-40`.
The new contraction proves exactly one inverse root in that cube, with
positive `D,N`, negative `Us,Uw`, `0<d,f<1`, and loss strictly below the
axis value. The centered affine bias satisfies

```
mu*(1-rho*d^2+rho*d)=rho*d,
```

so it is the same physical weak bias as common coordinates with `g=1`.
The original loss is C1 at that interface; the reconstructed root therefore
satisfies the original common-chart event equations. Their established
unique-root certificate identifies it with the original event, rather than
merely placing two potentially different roots in the same box.

The selector's common chart requires `g<1`; the affine chart includes zero
weak corner. Therefore the two descriptions do not contribute two orbits.
The inherited exhaustive localization gives one global orbit and two signed
configurations. Its established crossing direction remains the dependency
for the labels immediately below and above the event.

## Internal exchange

For the common and mixed charts use distinct triples of shape variables
and their own positive `D_s,D_m`. The new seven-equation root system has
three inverse stationary equations for each chart and the exact equality

```
(K_s-K_m)*D_s*D_m-N_s*B_s*D_m+N_m*B_m*D_s=0.
```

It has a fresh rational contraction in the original seven-dimensional
cube. All required denominator signs and strict chart inequalities hold
throughout the cube. The two `d` intervals are disjoint, proving that the
solutions are distinct physical sign orbits. Interval evaluation proves

```
d_s*N_s*D_m-d_m*N_m*D_s > 0,
```

so their physical interference magnitudes satisfy `t_s>t_m>0`. The original
stationarity identities and exact value equality map this root into the
old isolated exchange root. Its inherited global exclusion leaves precisely
these two orbits, hence four configurations. Along the already certified
smooth branches, the envelope derivative is `2*t^2`, so the strict
interference ordering gives the local crossing direction and transversality.

## Verification scope and failures

Both contractions reject a purported event root whose penalty center is
displaced by `10^-6`. The first attempted run failed because a logging field
collided with the logger's argument name; its error log is preserved as
`experiments/output/inverse-event-transport-v1`. The corrected run completed
successfully as `inverse-event-transport-v2`, with independent resource
sampling and a recorded exit status.

`certificates/projection-exception-controls-v1.json` separately records exact
CAD tests with leading-degree loss, repeated roots, and an identically zero
polynomial on an exceptional fiber. It rejects false constant truth claims
and false closed existential/universal claims. These finite tests do not
replace the general projection/lifting correctness proof.

Still open: unrestricted end-to-end selection at the exact event inputs;
unified complete ray-event output; the general coverage/dependency audit;
and independent reconciliation against all established phase evidence.
Neither the inherited global certificates nor the successful transport
checks alone close these obligations.

Reproduce from the repository root using the existing instrumented runner:

```
.venv/Scripts/python.exe research/mais-o51-smallest-superposition-model/solver/run_instrumented.py --log-dir research/mais-o51-smallest-superposition-model/experiments/output/inverse-event-transport-replay --interval 10 -- .venv/Scripts/python.exe -X int_max_str_digits=0 research/mais-o51-smallest-superposition-model/experiments/check_inverse_event_transport.py --report research/mais-o51-smallest-superposition-model/certificates/inverse-event-transport-replay.json
```

Use fresh output names; do not overwrite the accepted evidence.
