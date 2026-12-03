# Exact target interference window

Status: ANALYTICALLY_PROVED, 2026-11-29. At S=1/2,I=1,lambda=1/100, every global minimizer satisfies

    13/200 < t=|w1*w2| < 107/50.

Choose a=c=39/50, z=-39/50, b1=b2=7/48. These coordinates are feasible with w1=sqrt(39/50), w2=-w1. Exact chamber integration gives an objective strictly below 91/1000; the rational verification script checks this without relying on a stationary-root or global certificate.

For any configuration, min(a,c)<=sqrt(ac)=t. If t<=13/200, the universal scalar lower bound for that output gives J>=v(1-t)^2>= (5/48)(187/200)^2>91/1000. This applies to either interference sign and arbitrary biases, including axes. If t>=107/50, nonnegativity of reconstruction gives J>=t^2/50>= (107/50)^2/50>91/1000. Neither region can contain a global minimizer. Equality at the cutoffs is excluded strictly. The compact search box from T23 still supplies the remaining coordinate bounds.

Reproduce with `experiments/verify_target_search_window.py`. This independently certified exclusion shrinks the target search domain; it does not establish the winner inside the remaining window.
