# Computing the exact interval coordinates and reduced numerator

Given the point codes for nonzero $P,P'\in\Gamma$, the register
program can return exact values of $u(P),a(P'),b(P')$ and
$\operatorname{Num}(u(P))$.

**Proof sketch.** Read the two rational components of $y(P')$ as $a,b$.
For $x(P)=x_0+x_1\sqrt{13}\ne0$, compute
$u(P)=(x_0^2-13x_1^2)^{-1}$. Normalize this fraction and take
the absolute value of its numerator. The bound on $u(P)$
ensures the input to the inverse is nonzero.

## Depends on

- [The curve and its rational coordinates](../../elliptic-model/curve.md)

## Proof depends on

- [The bound on the norm coordinate](../../elliptic-model/places/reciprocal-norm-bound.md)
- [Exact arithmetic in Q(√13)](quadratic-field-operations.md)
- [Rational normalization](rational-normalization.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
