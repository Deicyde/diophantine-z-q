# Every permitted pair admits a prime configuration

For any input pair $j,k$ of the prescribed type, there is a two-star
prime configuration with those supports.

**Proof sketch.** Since $j\equiv7\pmod8$, $J$ is nonempty. Fix the first
centre and the subdivision edges. Choose the inserted primes
successively with residue $1\bmod8$. At each choice prescribe their
symbols at the known vertices of $J,K$ and earlier inserted primes.
Quadratic reciprocity supplies the reversed symbols because the
inserted primes are $1\bmod4$. Choose $p_0$ last with residue $3\bmod8$.
Prescribe its required bits at $J$ and its bits at the inserted primes
to be $0$ on the first star and $1$ on the second. These last bits
specify its symmetric links to the inserted primes. Taking each new
prime outside the already chosen primes gives the distinctness.

## Depends on

- [The two-star prime configuration](configuration.md)

## Proof depends on

- [Primes with prescribed Legendre bits](prescribed-prime.md)

## Sources

- [Selecting the inserted primes and the second centre](https://arxiv.org/html/2611.16130v2#S2.p14.1)
- [The order of the selections](https://arxiv.org/html/2611.16130v2#S2.p14.2)
