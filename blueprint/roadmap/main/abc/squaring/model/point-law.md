# Point codes and group operations over L are Diophantine

Encode $O$ by the zero tuple and an affine point over $L$ by a tag $1$ followed by the four coordinates each of $x,y$. The affine branch checks $y^2=x^3-d^2x$ in $L$. Negation is $(x,y)\mapsto(x,-y)$ and fixes $O$.

The same finite cases as for the group law over $F$ apply over $L$. Identity inputs and vertical pairs give explicit codes. An unequal-abscissa pair has the chord slope, and equal affine inputs with $y\ne0$ have the tangent slope. In the latter two cases impose the corresponding defined quotient and the polynomial formulas for the sum coordinates. The rational code of an $F$-point embeds in this code by setting the added components to zero.

## Depends on

- [Four-coordinate arithmetic over L](field-codes.md)
- [Point codes over F](../../elliptic-model/curve.md)

## Proof depends on

- [Defined quotients as polynomial relations](quotient-guards.md)
- [The case split for the group law in point codes](../../elliptic-model/coordinates/diophantine-group-law.md)

## Sources

- [The Gaussian subgroup and Diophantine conditions over L](https://arxiv.org/html/2611.16130v2#S5.SS4.p5.1)
