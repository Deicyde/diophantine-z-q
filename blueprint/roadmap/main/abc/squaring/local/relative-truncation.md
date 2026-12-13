# Truncation preserves the logarithm up to a relative error of valuation 24

For a nonidentity formal point $Q$ at a place above $p>25$, the truncation $f_D$ of $\log_{E_D}$ satisfies
$$\frac{f_D(z(Q))}{\log_{E_D}(z(Q))}\in1+\mathfrak p^{24}.$$
In particular $f_D(z(Q))\ne0$. At $O$ the logarithm and truncation both vanish.

**Proof sketch.** With $v(z(Q))\ge1$, every omitted term of degree $m$ has valuation at least
$$v(z(Q))+(m-1)v(z(Q))-v_p(m)\ge v(z(Q))+24.$$
The formal series converges, and the nonarchimedean valuation bound passes to its tail. The logarithm is an isometry at the given unramified places, so division by the logarithm subtracts exactly $v(z(Q))$.

## Depends on

- [The truncation polynomial](truncation-polynomial.md)

## Proof depends on

- [The valuation criterion for the formal group](formal-parameter.md)
- [The omitted-degree bound](omitted-degree-bound.md)
- [The isometry of the formal logarithm](../../../../multiplication/local/logarithm-isometry.md)

## Sources

- [§5.1, the relative truncation estimate](https://arxiv.org/html/2611.16130v2#S5.SS1.p2.1)
