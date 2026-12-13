# Addition in the canonical point codes is Diophantine

The graph of addition on the point codes of $E(F)$ is Diophantine over $\mathbb Q$.

**Proof sketch.** If either code is the identity, the output is the other code. For affine inputs with equal abscissas and opposite ordinates the output is the identity, including tangent doubling when $y=0$. For unequal abscissas use the chord slope with denominator $x_2-x_1$. For equal points with $y\ne0$ use the tangent slope with denominator $2y$. Use the usual abscissa and ordinate formulas in the two rational coordinates, imposing the corresponding slope equation and the nonvanishing conditions. These cases cover all pairs because equal abscissas force ordinates equal up to sign.

## Depends on

- [The curve and rational coordinates](../curve.md)

## Proof depends on

- [Canonical point codes](canonical-point-codes.md)
- [Arithmetic in rational coordinates](quadratic-coordinate-arithmetic.md)

## Sources

- [§4, the Diophantine group of doubles](https://arxiv.org/html/2611.16130v2#S4.p5.1)
