# The binomial logarithm and its degree-24 truncation

For $D=d,d^\sigma$, the logarithm of $E_D$ in $z$ is
$$\log_{E_D}(z)=\sum_{r\ge0}\frac{(-1)^r}{4r+1}\binom{2r}{r}D^{2r}z^{4r+1}.$$
Its truncation through degree $24$ is the polynomial with $0\le r\le5$. In each degree $m\ge1$ its logarithm coefficient is an algebraic integer divided by $m$.

**Proof sketch.** Use the binomial identity $\binom{-1/2}r 4^r=(-1)^r\binom{2r}r$ in the differential and integrate term by term with constant term zero. Only degrees $1$ modulo $4$ occur, so the last retained degree is $21$ and the first possible omitted degree is $25$.

## Depends on

- [The curve and its rational coordinates](../../elliptic-model/curve.md)

## Proof depends on

- [The invariant differential](invariant-differential.md)
- [The generic expansion of the formal logarithm](../../../../multiplication/local/formal-logarithm.md)
- [Integrality of $d$ and $d^sigma$](../../elliptic-model/descent/integral-basis.md)

## Sources

- [§5.1, equation (5.2)](https://arxiv.org/html/2611.16130v2#S5.SS1.p1.1)
