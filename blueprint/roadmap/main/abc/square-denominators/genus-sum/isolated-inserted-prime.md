# An isolated inserted prime makes a factor weight zero

Let a factor $h>1$ of residue $1,3$ or $7\bmod8$ in either
configuration contain an inserted prime $\ell$ and neither of its
original neighbours. Then $\gamma(h)=0$.

**Proof sketch.** The inserted prime has $y_\ell=z_\ell=0$.
Its row in $A_h$ is zero, including the diagonal. If another prime
$v$ divides $h$, delete at $v$ in either minor of (2.5) and retain
this zero row, also zero in the border. If $h=\ell$, use the bordered
determinant consisting of $z_\ell=0$.

## Depends on

- [The two-star prime configuration](../stars/configuration.md)
- [Genus weights](factor-partitions.md)

## Proof depends on

- [The Rédei minors in (2.5)](redei-minors.md)

## Sources

- [The isolated row and the singleton factor](https://arxiv.org/html/2611.16130v2#S2.p21.1)
