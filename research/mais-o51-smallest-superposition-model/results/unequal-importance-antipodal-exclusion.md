# Equal-magnitude antipodal exclusion for unequal feature importance

Status: ANALYTICALLY_PROVED, independently audited against the stated dependencies on 2026-11-28.

Assume `0<S<1`, `I>0`, `lambda>0`, independent inputs with law `S delta_0+(1-S)Uniform[0,1]`, and the objective in `PROBLEM.md`. Let `F(alpha,z,b)` be the one-output loss. If a **non-axis global minimizer** has `w_2=-w_1!=0`, then `I=1`. Equivalently, if `I!=1`, no global minimizer can have nonzero equal-magnitude antipodal weights. This does not exclude unequal-magnitude opposite-sign weights, and says nothing about an equal-magnitude same-sign point.

Proof. Set `r=w_1^2=w_2^2>0`, so `z=w_1w_2=-r`. By the proven uniqueness of the opposite-sign optimal bias (T24), both bias coordinates must equal the same number `b_*`: their separate objectives are `F(r,-r,b_1)` and `I F(r,-r,b_2)`, and multiplication by `I>0` does not change the bias minimizer. Let `D=partial_alpha F(r,-r,b_*)`. The established necessary signal-derivative theorem (T10) says `D<0` at any non-axis global minimizer. Now hold `t=|z|=r` and the biases fixed, vary `a=w_1^2>0`, and put `c=t^2/a`. This is a feasible smooth weight variation through the claimed minimizer. The penalty `2lambda t^2` stays constant, as does the cross coefficient `z=-t`. Differentiating at `a=t` gives

    d/da [F(a,-t,b_*) + I F(t^2/a,-t,b_*) + 2lambda t^2]_(a=t)
      = D - I D = (1-I)D.

At a smooth local minimizer this derivative is zero. Since `D<0`, we obtain `I=1`. The same proof works for the other simultaneous weight-sign representative because `a,c,z` are unchanged.

Boundary audit: `r>0` ensures the `a` variation is interior and all divisions are legitimate. The one-output loss is continuously differentiable across activation interfaces, so the displayed derivative exists even if `b_*` lies on an interface. Bias uniqueness is needed to identify `b_1=b_2`; signal negativity is needed to divide by `D`. Neither premise follows from numerical phase plots. The result concerns global minimizers only; stationary or local points may behave differently.
