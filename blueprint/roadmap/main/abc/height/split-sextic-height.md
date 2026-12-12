# Proposition 3.1 from abc

Under the uniform *abc* bound at exponent $32/31$, there is a real $H\ge1$
such that for every $x\in\mathbb Q$ with $G(x)\ne0$,

$$h(x)\le H M(x)^{24}.$$

Here $h(a/b)=\log\max(|a|,b)$ for a reduced fraction with $b>0$,
and $M(x)$ uses positive odd valuations at primes greater than $25$.

**Proof sketch.** Divide the triple by $\gcd(|A|,C)$ and move any
negative term to the opposite side. This gives coprime positive summands
whose sum is at least $c_1 X^8/(27\cdot 2^8)$, with radical at most
$\operatorname{rad}(|ABC|)$. Apply the bound and use the radical estimate.
The exponents are $8\cdot31=248$ and $15\cdot16=240$, so
$X^8\ll M(x)^{16}$. In particular $X\ll M(x)^2$, hence
$h(x)\le c+2\log M(x)\le HM(x)^{24}$ for a suitable uniform $H$.

## Depends on

- [The instance of abc](abc-bound.md)
- [The sextic and its odd prime support](sextic.md)

## Proof depends on

- [A degree-eight abc triple](abc-triple.md)
- [The radical bound](radical-bound.md)

## Sources

- [The conclusion of Proposition 3.1 and the replacement proof](../../../../sources/bhargava-burungale.md#sextic-height)
