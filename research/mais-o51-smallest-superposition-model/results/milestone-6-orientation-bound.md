# A global necessary bound for the reversed feature orientation

**Verified analytic lemma.** Let 0<S<1, 0<I<1 and lambda>0. Every global
non-axis minimizer has its more important squared signal a=w1^2 satisfying

    a > 1-sqrt(I/(1+I)) > 1-1/sqrt(2).

Consequently a non-axis global winner with interference
t=|w1*w2|<=1-sqrt(I/(1+I)) must have feature 1 strictly stronger. In particular the
reversed orientation is uniformly absent near the optimal first-feature axis.
This is a necessary bound, not a proof that the reversed orientation occurs
elsewhere or that feature 1 is always stronger.

Proof. Let R1,R2 be the two unweighted reconstruction losses of a global
configuration, with its optimal biases. Swapping features preserves the
penalty and changes the objective by (1-I)*(R2-R1). Hence R1<=R2 at a
global winner. Also J<=I*v by the first-feature axis trial. If 0<=a<=1,
the established scalar bound gives R1>=v*(1-a)^2. Since the non-axis
penalty 2*lambda*t^2 is strictly positive,

    I*v >= J > R1+I*R2 >= (1+I)*R1 >= (1+I)*v*(1-a)^2.

Division by v>0 and positive square-root selection on 0<=a<=1 give the
claimed bound. For a>1 it holds immediately. If feature 2 is at least as
strong, then t=sqrt(a*w2^2)>=a>1-sqrt(I/(1+I)), proving the interference
statement. The lower bound uniform over I<1 follows from I/(1+I)<1/2.
Strictness uses lambda>0 and t>0; neither endpoint is covered by this lemma.

For polynomial root selection use (1+I)*(1-a)^2<I together with 0<=a<=1;
the condition a>1 is handled separately. This avoids adding a radical to
the candidate equations.

Dependencies: axis classification and scalar reconstruction bound in
`scalar-reduction-theorems.md`, plus the exact feature-swap identity. The
lemma is used in the small-ratio proof for the newly certified continuous
unequal disappearance endpoint.
