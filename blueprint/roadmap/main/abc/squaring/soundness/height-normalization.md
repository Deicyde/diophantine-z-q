# Absolute logarithmic height over the quadratic field

Write $h_F$ for the absolute logarithmic height of an element of $F$. It is the sum of the usual local contributions with local degree weights divided by $[F:\mathbb Q]=2$. For $a\in\mathbb Q$, this gives $h_F(a)=h(a)$.

At each rational place, the sum of the local degrees of the places of $F$ above it is $[F:\mathbb Q]$. The local absolute values extending the same rational absolute value agree on $a$, so those weights cancel the normalizing denominator. For the number-field instance of Mathlib's height, use $h_F=\operatorname{logHeight}_1/[F:\mathbb Q]$.

## Depends on

- [The ground field](../../elliptic-model/curve.md)
- [The rational height](../../height/sextic.md)

## Sources

- [Absolute height in the uniform comparison](https://arxiv.org/html/2611.16130v2#S5.SS3.p3.1)
- [Comparison with the rational coefficients](https://arxiv.org/html/2611.16130v2#S5.SS3.p3.3)
- [Mathlib NumberField.logHeight₁_eq and totalWeight_eq_finrank](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Height/NumberField.lean#L111-L159)
