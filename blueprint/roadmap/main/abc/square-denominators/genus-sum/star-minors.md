# Both star factors have genus weight one

For $D=n$ and $nk$, each factor consisting of the present
original vertices and inserted primes of one star has $\gamma=1$.

**Proof sketch.** Use the principal minor of (2.5) at the centre.
If an original leaf is present, its inserted neighbour has diagonal
zero in the original matrix. After deleting the centre, the inserted
row and column each have a unique nonzero entry, at that original leaf.
Expanding along the row and then the column removes the pair with
coefficient $1$. This uses only submatrices of the original minor, so
arbitrary entries between original vertices do not enter the expansion.
For the second star when $D=n$, its original leaves are absent and
the minor on its inserted vertices is the identity. The complete
pair deletions end in an empty determinant, also equal to $1$.

## Depends on

- [The two-star prime configuration](../stars/configuration.md)
- [The two twist parameters](../stars/twist-parameters.md)
- [The two star factors](surviving-partition.md)

## Proof depends on

- [The Rédei minors in (2.5)](redei-minors.md)

## Sources

- [Removing centre and leaf pairs in the surviving minors](https://arxiv.org/html/2611.16130v2#S2.p24.1)
