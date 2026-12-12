# A radical bound using odd prime valuations of the sextic

Let $A,B,C,Q,X,a,b$ be as in the degree-eight identity. For $G(x)\ne0$,
let $M(x)$ be the product of the primes $p>25$ for which $v_p(G(x))$
is positive and odd. There is an absolute $c_2>0$ such that

$$\operatorname{rad}(|ABC|)^2\le c_2 X^{15} M(x).$$

**Proof sketch.** Set $D_5=\prod_{r\in\{-5,-3,-1,1,3\}}(a-rb)$.
The square of the radical of $D_5$ divides $|D_5|$ times its
squarefree part, since an even positive valuation is at least two.
If $p>25$ divides $D_5$, then $p\nmid b$ and $p$ divides just one of
the six linear factors. Thus every such odd prime divisor of $D_5$
lies in $M(x)$. The squarefree part is at most
$M(x)\prod_{p\le25}p$, and $|D_5|\ll X^5$. The factorization of the
triple gives $\operatorname{rad}(|ABC|)\le
6b\,|Q|\,\operatorname{rad}(|D_5|)$, with $|Q|\ll X^4$.
Squaring gives the stated exponent.

## Depends on

- [A degree-eight abc triple](abc-triple.md)
- [The sextic and its odd prime support](sextic.md)

## Sources

- [Project argument for the height estimate in Proposition 3.1](../../../../sources/bhargava-burungale.md#sextic-height)
