# $\mathbb Z[\sqrt2]$ is a principal ideal domain

The ring $\mathbb Z[s]$ is a principal ideal domain. Consequently it is a unique factorization
domain with fraction field $K_0$: every $x\in K_0^\times$ is $x=u\prod_\pi\pi^{v_\pi(x)}$ with
$u\in\mathbb Z[s]^\times$, $\pi$ running over a set of representatives of the prime elements up
to units, and integers $v_\pi(x)$, almost all zero, uniquely determined by $x$. The valuations
satisfy $v_\pi(xy)=v_\pi(x)+v_\pi(y)$ and $v_\pi(x+y)\ge\min(v_\pi(x),v_\pi(y))$, with equality
when the two valuations differ.

**Proof sketch.** $\mathbb Z[s]$ is Euclidean for $|\operatorname N|$. Given
$a,b\in\mathbb Z[s]$, $b\ne0$, write $a/b=u+vs$ and let $q=\lfloor u\rceil+\lfloor v\rceil s$
with nearest integers; then $|\operatorname N(a/b-q)|\le\max(\tfrac14,\tfrac24)<1$, so
$a=qb+\rho$ with $|\operatorname N(\rho)|<|\operatorname N(b)|$. A Euclidean domain is a
principal ideal domain, hence a unique factorization domain. For a prime $\pi$, $v_\pi$ is the
valuation of $K_0$ attached to the nonzero prime ideal $(\pi)$, which gives the two valuation
rules. Factoring the numerator and the denominator of $x=a/b$ into primes gives the factorization
of $x$, and its exponents are unique because the valuation at $\pi$ of
$u\prod_{\pi'}\pi'^{e_{\pi'}}$ is $e_\pi$. The manuscript instead gets class number one from the
Minkowski bound $\frac{2!}{2^2}\sqrt8=\sqrt2<2$.

## Depends on

- [The field $K_0=\mathbb Q(\sqrt2)$](../../curve/quadratic-field.md)

## Proof depends on

- [Pair arithmetic represents the quadratic field](../../syntax/field-pair-arithmetic.md)

## Sources

- [Class number and units](../../../sources/model-locators.md#class-number-and-units)
