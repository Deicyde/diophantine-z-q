# A short interval and a square denominator force integrality

Suppose Proposition 3.1 holds with $H\ge1$ and choose an integer
$C_0$ with $\log C_0>H+\log16$. The rational membership
criterion implies $q\in\mathbb Z$.

**Proof sketch.** Since $u>0$, the equation forces $g\ne0$. Set
$c=u^2/g$ and substitute $(us,ut,u^4 z/g^2)$ in the
square-denominator equation. For every $p\mid M(16q+8)$ the
valuation of $c$ is odd, so the obstruction forces it positive.
Hence $M(16q+8)\mid\operatorname{Num}(u)$. If $q=m/n$ is
reduced, the denominator of $16q+8$ is $n/\gcd(n,16)$.
The height bound yields
$\log(n/16)\le H\operatorname{Num}(u)^{24}$, so
$b-a<1/n$. Two distinct points $q$ and an integer in the interval
would be separated by at least $1/n$.

## Depends on

- [The rational membership criterion](criterion.md)

## Proof depends on

- [The split-sextic height estimate](../height/split-sextic-height.md)
- [The square-denominator obstruction](../square-denominators/obstruction.md)

## Sources

- [Soundness of Theorem A in §6, in particular (6.1)](../../../../sources/bhargava-burungale.md#defining-the-actual-integers)
