# The torsion of $E(K_0)$ is the full two-torsion

Every point of finite order in $E(K_0)$ lies in $E(K_0)[2]=\{O,(0,0),(d,0),(-d,0)\}$. Thus the
torsion subgroup of $E(K_0)$ is $E(K_0)[2]$, of order $4$. The same holds for $C(K_0)$, whose
torsion subgroup is $C(K_0)[2]=\{O,(0,0),(\delta,0),(-\delta,0)\}$.

In particular $P_0$ has infinite order, since its ordinate is nonzero, so $P_0\notin E(K_0)[2]$.
This part of Proposition 3.1 does not use the Mordell-Weil hypothesis.

**Proof sketch.** Apply reduction with $\pi=5+2s$, $\rho(a+bs)=a+6b\bmod17$ and with $\pi=5-s$,
$\rho(a+bs)=a+5b\bmod23$, both for $A=-d^2$; by the point counts both reductions are
good, with $20$ and $24$ points. Reduction at $p\in\{17,23\}$ keeps the order of a point of
prime order $q\ne p$, so a point of odd prime order $q$ has $q\mid20$ if
$q\ne17$ and $q\mid24$ if $q\ne23$. Neither $5$ nor $17$ divides $24$, and the only other prime
dividing $20$ is $2$; so $E(K_0)$ has no point of odd prime order. Let $T$ have finite order
$n=2^km$ with $m$ odd. If $m>1$ and $q$ is a prime factor of $m$, then $[n/q]T$ has order $q$,
which is impossible; so $n=2^k$. There is no point of order four: if $[4]U=O$, then
$[2]U\in E(K_0)[2]$ and $\alpha([2]U)=\alpha(U)^2=1$ for the Kummer map $\alpha=\alpha_{-d^2}$, a
homomorphism, while $\alpha$ takes the values $-d^2\equiv-1$, $d$, $-d$ at $(0,0)$, $(d,0)$,
$(-d,0)$, none of them a square in $K_0$ ($-1$ is negative, and $\pm d$ have valuation $1$ at
the prime $d$); so $[2]U=O$. If $k\ge2$, applying this to $U=[2^{k-2}]T$ gives $[2^{k-1}]T=O$,
against the order of $T$. Hence $n\mid2$ and $T\in E(K_0)[2]$. The statement for $C$ follows
through the isomorphism $\theta$.
Finally $y(P_0)\ne0$, while every point of $E(K_0)[2]$ is $O$ or has ordinate $0$.

## Depends on

- [The generator curve $E$](../../curve/generator-curve.md)
- [The change of variables to $C$](coordinate-change.md)
- [The point $P_0$](../../curve/generator-point.md)

## Proof depends on

- [Reduction is injective on prime-to-$p$ torsion](reduction-torsion.md)
- [Point counts at $(17,s-6)$ and $(23,s-5)$](reduction-point-counts.md)
- [The coordinates of $P_0$ satisfy the curve equation](../../curve/generator-point-equation.md)
- [The Kummer map is a homomorphism](kummer-homomorphism.md)
- [The first descent image has order eight](first-descent-image.md)

## Sources

- [Torsion bound](../../../sources/model-locators.md#torsion-bound)
