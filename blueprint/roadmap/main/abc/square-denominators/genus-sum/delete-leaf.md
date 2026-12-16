# Deleting an inserted prime with a single neighbour preserves a factor weight

Let a factor $h$ of residue $1,3$ or $7\bmod8$ in either configuration
contain an inserted prime $\ell$ and exactly one original neighbour
$p$. Then $h/\ell>1$ has the same residue and
$\gamma(h)=\gamma(h/\ell)$.

**Proof sketch.** In (2.5) choose $v=p$. The row of $\ell$ has its
diagonal $1$ as its only nonzero entry in the retained columns,
since $p$ was deleted and $z_\ell=0$. Expand along the row. Deleting
$\ell$ from the prime set only changes the diagonal at $p$, whose
column has already been removed. Thus the reduced determinant is
the same minor for $h/\ell$.

## Depends on

- [The two-star prime configuration](../stars/configuration.md)
- [Genus weights](factor-partitions.md)

## Proof depends on

- [The Rédei minors in (2.5)](redei-minors.md)

## Sources

- [The Rédei deletion rule at a single neighbour](https://arxiv.org/html/2611.16130v2#S2.p21.1)
