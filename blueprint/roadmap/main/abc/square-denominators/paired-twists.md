# Two twists with prescribed descent line and odd genus sum

Let $j,k$ be coprime positive squarefree integers with
$j\equiv7\bmod8$, $k\equiv1\bmod8$, each a square modulo every prime
dividing the other. There is a positive squarefree $n\equiv5\bmod8$,
divisible by $j$ and prime to $k$, for which both $D=n,nk$ have
the following properties.

- The solutions of (2.2) form a line whose nonzero vector has first
  component the characteristic vector of the prime support of $j$.
- The genus sum in (2.4) is odd. This sum ranges over factorizations
  with one factor $7\bmod8$, one $3\bmod8$, and unordered factors
  $1\bmod8$, all greater than one. A term is the product of the
  parities of the orders of the square subgroups of the associated
  imaginary quadratic class groups.

**Proof sketch.** Prescribe Legendre symbols for the two subdivided
stars using reciprocity, the Chinese remainder theorem and Dirichlet.
For the descent line, eliminate the inserted prime rows and check
the two-by-two system (2.3), including a missing leaf when $D=n$.
For the genus sum, use the Rédei minors (2.5) to erase an inserted
prime with one neighbour in its factor. Pair factorizations by
moving the inserted prime of the first edge with separated endpoints.
The two-star factorization survives with both determinants $1$.
These matrix and parity calculations can be verified with the
prime configuration held fixed before proving the supply of primes.

## Depends on

- [The conditions on the input pair](stars/configuration.md)
- [The descent equations](kummer/system.md)
- [The genus sum of class numbers](../../../redei/class-number-genus-sum.md)

## Proof depends on

- [Existence of the prime configurations](stars/choose-primes.md)
- [The two squarefree twist parameters](stars/twist-parameters.md)
- [The descent line with first support at j](stars/first-component.md)
- [Oddness of the class-number genus sum](genus-sum/oddness.md)

## Sources

- [Prime construction in the proof of Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2.p14.1)
- [The descent line](https://arxiv.org/html/2611.16130v2#S2.p17.1)
- [Oddness of the genus sum](https://arxiv.org/html/2611.16130v2#S2.p24.1)
