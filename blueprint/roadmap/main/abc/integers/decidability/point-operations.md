# A register routine for the curve group law

There are terminating routines computing $P+Q$ and $-P$ on
the point codes of $E(F)$, including the identity.

**Proof sketch.** For negation keep $x$, negate $y$, and preserve the identity.
For addition first test the identity tags. For affine points with
$x_1\ne x_2$, use slope $\lambda=(y_2-y_1)/(x_2-x_1)$.
For equal abscissas and $y_2=-y_1$, output the identity.
The remaining equal-abscissa case has $y_1=y_2\ne0$ since their
squares agree. Use slope $\lambda=(3x_1^2-d^2)/(2y_1)$.
The finite output is $(x_3,y_3)$ with
$x_3=\lambda^2-x_1-x_2$ and $y_3=\lambda(x_1-x_3)-y_1$.
In every branch use exact field arithmetic and prove the output
represents the group-law value.

## Depends on

- [The curve and its rational coordinates](../../elliptic-model/curve.md)

## Proof depends on

- [Exact arithmetic in Q(√13)](quadratic-field-operations.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
