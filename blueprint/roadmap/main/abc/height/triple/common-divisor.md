# A uniform bound for the common divisor

The positive common divisor $\gcd(|A|,C)$ divides $27\cdot2^8$.

**Proof sketch.** Reducing the expression for $A$ modulo $b$ gives $-a^8$.
Coprimality of $a,b$ gives $\gcd(|A|,b)=1$ and hence
$\gcd(|A|,b^8)=1$. Since $C=(27\cdot2^8)b^8$, cancel $b^8$ from
the divisibility by $\gcd(|A|,C)$.

## Depends on

- [The degree-eight forms](forms.md)

## Sources

- [Project proof of the conclusion of Proposition 3.1](../../../../../sources/bhargava-burungale.md#sextic-height)
