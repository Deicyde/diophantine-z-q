# Moving an inserted prime between the factors of separated endpoints preserves weight

Consider a nonzero summand of (2.4) for $D=n$ or $nk$. If a
complete original edge has endpoints in two different factors,
its inserted prime lies in one of those factors. Moving it
to the other factor preserves the factor residues, the positions
of all original vertices, and the product of factor weights.

**Proof sketch.** An isolated inserted prime would give a zero
factor weight. Each of the two endpoint factors has exactly one
neighbour of the inserted prime and remains nonempty after the move.
Deleting the prime from either endpoint factor leaves the same weight
as keeping it there, and its residue modulo $8$ is $1$.

## Depends on

- [The two-star prime configuration](../stars/configuration.md)
- [The factorization and set-partition forms agree](factor-partitions.md)

## Proof depends on

- [Isolated inserted primes give zero weight](isolated-inserted-prime.md)
- [The deletion rule for one neighbour](delete-leaf.md)

## Sources

- [Moving a single inserted prime between factors](https://arxiv.org/html/2611.16130v2#S2.p22.1)
