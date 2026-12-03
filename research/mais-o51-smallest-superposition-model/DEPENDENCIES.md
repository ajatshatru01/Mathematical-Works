# Current dependency graph

Theorem identifiers refer to THEOREMS.md; dates and status supersede historical LEMMA_GRAPH.md summaries.

```mermaid
graph TD
  T01[Moments T01] --> T05[Axis optimum T05]
  T08[Scalar residual T08] --> T06[Scalar optimum T06]
  T06 --> T07[Universal lower bound T07]
  T08 --> T09[Interference derivative T09]
  T09 --> T10[Bias bounds and signal derivative T10]
  T08 --> T24[Unique negative-sign bias T24]
  T10 --> T24
  T07 --> T23[Explicit compact bounds T23]
  T10 --> T23
  T05 --> T23
  T07 --> T11[Global threshold upper bound T11]
  T11 --> T13[Sparse limit T13]
  T12[Explicit witnesses T12] --> T13
  T16[Chamber integrals T16] --> T25[Independent moment check T25]
  T16 --> T21[72 systems T21]
  T04[Existence T04] --> T22[Finite critical value reduction T22]
  T21 --> T22
  T10 --> T26[Reverse stationary map T26]
  T24 --> T29[Exact bias subsolver T29]
  T16 --> T29
  T24 --> T30[Restricted symmetric certificate T30]
  T22 --> G[Unrestricted certified solver T32]
  T23 --> G
  T26 --> G
  T29 --> G
  T30 --> G
  T31[Truncated power identity T31] --> G
  T27[Regularization geometry T27] --> T28[Threshold and coexistence T28]
  T23 --> T28
  T16 --> T37[Pos-bias non-uniqueness T37]
  T07 --> T38[Pos-bias sublevel uniqueness T38]
  T16 --> T38
  G --> Slice[Complete S=1/2, I=1 slice T36]
  T28 --> Slice
  T35[Large-t envelope H_half T35] --> Slice
  Slice --> Full[Full global diagram - UNRESOLVED]
  T38 --> Full
```

L5c-rem and the proposed three-chamber reduction are optional simplifications, not assumed dependencies of G. T30 contributes a rigorously selected competitor; it does not certify G.
