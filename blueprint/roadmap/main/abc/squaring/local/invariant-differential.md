# The invariant differential in the local parameter

For either coefficient $D=d$ or $D=d^\sigma$, the invariant differential of $E_D:y^2=x^3-D^2x$ is
$$\frac{dx}{2y}=\frac{dz}{\sqrt{1+4D^2z^4}}$$
in the formal parameter $z=-x/y$, using the square root with constant term $1$.

**Proof sketch.** From the curve equation, $\rho=z^2(1-D^2\rho^2)$ with $\rho=1/x$ near $O$. Differentiation gives $(1+2D^2z^2\rho)d\rho=2\rho\,dz/z$, while $dx/(2y)=z\,d\rho/(2\rho)$. The same algebraic equation for $\rho$ gives $(1+2D^2z^2\rho)^2=1+4D^2z^4$. The constant term fixes the square root.

## Depends on

- [The curve and its rational coordinates](../../elliptic-model/curve.md)

## Proof depends on

- [The expansion of the invariant differential gives the formal logarithm](../../../../multiplication/local/formal-logarithm.md)

## Sources

- [§5.1, the differential used for (5.2)](https://arxiv.org/html/2611.16130v2#S5.SS1.p1.1)
