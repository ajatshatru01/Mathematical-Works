# Milestone 4 — Complete classification at equal feature importance

**Verified, computer-assisted.** For every \(0<S<1\), \(I=1\), and \(\lambda>0\), the following table classifies all global minimizer configurations. Counts include their optimal biases. Write \(C=\lambda_c(S,1)\) for disappearance. In rows with an exchange \(T\), the three entries in the middle column correspond to \((0,T)\), \(T\), and \((T,C)\), in order.

| Sparsity | Winners below \(C\) | Winners at \(C\) | Winners above \(C\) |
|---|---|---|---|
| \(0<S<S_0\) | 4 asymmetric | 4 asymmetric + 4 axes | 4 axes |
| \(S_0\le S\le S_2\) | 4 asymmetric | 4 axes | 4 axes |
| \(S_2<S<S_x\) | 2 symmetric → 6 tied → 4 asymmetric | 4 axes | 4 axes |
| \(S_x\le S<S_B\) | 2 symmetric | 2 symmetric + 4 axes | 4 axes |
| \(S=S_B\) | 2 symmetric | 2 symmetric + 4 asymmetric + 4 axes | 4 axes |
| \(S_B<S<1\) | 2 symmetric → 6 tied → 4 asymmetric | 4 asymmetric + 4 axes | 4 axes |

A symmetric non-axis orbit has equal weight magnitudes, opposite signs and equal biases. An asymmetric orbit has unequal magnitudes and opposite signs. Every six-way interior tie consists of one symmetric and one asymmetric orbit. In the rows with an exchange, \(T\) is the unique positive subthreshold penalty at which the optimized losses of those two orbits agree. All non-axis winners have positive biases. Disappearance is continuous exactly on \([S_0,S_x)\). The other sparsities have positive-interference coexistence at \(C\).

## Boundary definitions and verification

- \(S_0\) is the unique root in \((0,1)\) of \(144S^6-360S^5+129S^4-12S^3-26S^2-4S+1\), approximately 0.133555. The optimized local threshold gives \(C\) throughout \([S_0,S_x)\). [Dense rays](milestone-4-dense-rays.md) and [disappearance theorem](milestone-4-intermediate-disappearance.md).
- \(S_2\in(0.29359,0.29361)\) is the unique zero-penalty symmetry exchange in the low interval. At \(S_2\) every positive subthreshold penalty selects the asymmetric orbit. The activation changes of that orbit have two additional boundaries, \(S_1\in(0.26639,0.26641)\) and \(S_\star\in(0.34410,0.34414)\). [Low-sparsity exchange and chamber theorem](milestone-4-low-ray-exchange.md) and [continuation to the central interval](milestone-4-intermediate-rays.md).
- \(S_x\in(10520508391/20971520000,21041016799/41943040000)\) is the crossing of the optimized local and symmetric disappearance penalties. \(S_B\in(0.76338,0.76339)\) is the threshold tie of the symmetric and asymmetric orbits with the axes. Throughout \([S_x,S_B]\), \(C\) is the optimized symmetric disappearance penalty. [Lower crossing](milestone-4-global-crossing.md), [central rays](milestone-4-central-rays.md) and [upper crossing](milestone-4-sparse-exchange.md).
- For \(S_B<S\le9/10\) the isolated, decreasing asymmetric stationary branch and the symmetric branch have one exchange. For \(9/10\le S<1\), two bounded coordinate charts cover the singular endpoints. Their exact shape equations give one possible unequal stationary curve. A validated interval cover orders its folds, imposes strict increase of interference, and rules out multiple winning unequal ratios at a fixed penalty. A separate tie comparison gives the unique exchange with the symmetric orbit. [Upper-ray proof](milestone-4-upper-rays.md) and [final sparse-tail proof and replay](milestone-4-sparse-tail-curve.md).

The all-sparsity statement uses the finite covers directly. The analytical sparse-limit theorem also gives the asymptotic positions of both transitions as \(S\) tends to one. [Sparse-limit expansions](milestone-4-sparse-full-rays.md).
