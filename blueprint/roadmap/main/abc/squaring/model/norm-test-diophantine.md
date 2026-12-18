# The individual norm test is a Diophantine relation

The predicate $\mathcal C$ on the rational point codes and the rational parameter $\xi$ is Diophantine over $\mathbb Q$. Guard $G(\xi)\ne0$ and use six independent Gaussian witness triples. For each triple take the nine arguments and impose the nine guarded quotients defining $H_R$, then multiply to get $W_k$. Form $Y=\prod_k(1-W_k)$ and $w_0=1-\operatorname N_{L/\mathbb Q}Y$. The equation for $c$ and the existential equation for $D(c)$ have rational coefficients. Quantify the intermediate variables and all witness codes.

These operations use finite conjunction and existential projection, with the finite case splits from the point codes. Polynomial equations can be conjoined by a sum of squares and disjoined by a product over $\mathbb Q$.

## Depends on

- [All clauses of the norm test](../norm-test.md)
- [The square-denominator equation](../../square-denominators/equation.md)

## Proof depends on

- [The auxiliary point and ratio expressions](auxiliary-arguments.md)
- [Polynomial nonvanishing and defined quotient graphs](quotient-guards.md)
- [The norm as a rational polynomial](field-norm.md)
- [Diophantine membership of the input points in Γ](../../elliptic-model/coordinates/diophantine-doubles.md)

## Sources

- [Definition 5.3](https://arxiv.org/html/2611.16130v2#S5.Thmtheorem3)
- [Compilation into rational equations](https://arxiv.org/html/2611.16130v2#S5.SS4.p5.1)
- [EquationCompression and independent witnesses for conjunction and disjunction](https://github.com/Deicyde/diophantine-z-q/blob/a523703cea890d5e909f0e41749af8e497c471e9/lean/ZInQ/EquationCompression.lean#L189-L228)
