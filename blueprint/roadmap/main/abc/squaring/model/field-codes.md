# Biquadratic arithmetic in four rational coordinates

Use $1,\sqrt{13},i,i\sqrt{13}$ as a rational basis of $L$. View a rational number as a tuple supported at $1$, and an element of $F$ as a tuple supported at $1,\sqrt{13}$. Sum and negation are rational linear, and multiplication is bilinear with rational coefficients by $(\sqrt{13})^2=13$, $i^2=-1$. The conjugation $\sigma$ is rational linear with signs $(+,-,+,-)$.

The first two basis vectors are a basis of $F$. Since $F$ is real, $1,i$ are an $F$-basis of $L$, giving the stated basis and unique rational coefficients. Compute products by $(a+ib)(c+id)=(ac-bd)+i(ad+bc)$ using the quadratic-field coordinate operations on $a,b,c,d\in F$. Equality in $L$ is coordinatewise equality in this basis.

## Depends on

- [The ground field and rational coordinates](../../elliptic-model/curve.md)
- [The extension and conjugation](../local/gaussian-action.md)

## Proof depends on

- [Arithmetic in the two rational coordinates of F](../../elliptic-model/coordinates/quadratic-coordinate-arithmetic.md)

## Sources

- [Rational equations over L in the proof of Proposition 5.1](https://arxiv.org/html/2611.16130v2#S5.SS4.p5.1)
