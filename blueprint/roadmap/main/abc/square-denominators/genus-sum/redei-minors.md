# Rédei's formula in the minors of (2.5)

For positive squarefree $h>1$ of residue $1,3$ or $7\bmod8$, form
$A_h,z_h$ using its own prime support. For every prime $v\mid h$,
$$\gamma(h)=\begin{cases}
\det A_h^{(v,v)} & h\equiv3,7\pmod8,\\
\det(A_h^{(v)}\mid z_h) & h\equiv1\pmod8.
\end{cases}$$
The superscripts delete the indicated row and column, or just the
column, and the empty determinant is $1$.

**Proof sketch.** Rédei's formula identifies $\gamma(h)$ with
the existing residue-bit $g$ of the full prime block. The matrices
$A_h$ and the block Laplacian have identical off-diagonal bits and
diagonals fixed by zero row sums. For $3,7\bmod8$, the $y$ sum is $1$,
and the equal-cofactor formula gives the indicated principal minor.
For $1\bmod8$, the $y$ sum is zero, and the determinant with column
$v$ replaced by $z_h$ is precisely $g$. Moving the replacement
column to the end does not change the determinant in characteristic $2$.

## Depends on

- [The matrices and Legendre bits](../kummer/system.md)
- [The genus class number](../../../../redei/genus-class-number.md)

## Proof depends on

- [Rédei's formula](../../../../redei/redei-formula.md)
- [The principal cofactor for nonzero $y$ sum](../../../../rank-5b/genus-sum/redei-g-cofactors.md)
- [The bordered determinant for zero $y$ sum](../../../../redei/bits/kernel-and-g.md)

## Sources

- [The two minors in (2.5)](https://arxiv.org/html/2611.16130v2#S2.p20.1)
- [The deletions and the empty-minor convention](https://arxiv.org/html/2611.16130v2#S2.p20.2)
