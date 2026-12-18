# Rédei's formula in the minors of (2.5)

For positive squarefree $h>1$ of residue $1,3$ or $7\bmod8$, form
$A_h,z_h$ using its own prime support. For every prime $v\mid h$,
$$\gamma(h)=\begin{cases}
\det A_h^{(v,v)} & h\equiv3,7\pmod8,\\
\det(A_h^{(v)}\mid z_h) & h\equiv1\pmod8.
\end{cases}$$
The superscripts delete the indicated row and column, or just the
column, and the empty determinant is $1$.

**Proof sketch.** In the odd-prime columns of the Rédei matrix the
off-diagonal entries are $[q/p]$ and the diagonal is
$[(h/p)/p]=\sum_{q\ne p}[q/p]$, so these columns give $A_h$.
There is a ramified column at $2$ exactly when $h\equiv1\pmod4$, with
entries $[2/p]$. Rédei's 4-rank theorem says $\gamma(h)=1$ exactly when
the kernel is spanned by the vector with all odd-prime entries $1$
and entry $0$ at $2$ if present.

For $h\equiv3,7\pmod8$, the row sums vanish by definition. The column
sums also vanish. Reciprocity gives the sum at $q$ as
$y_q\sum_{p\ne q}y_p=y_q(1+y_q)=0$, since $\sum_p y_p=1$.
If the rank is $t-1$ for $t$ primes, deleting column $v$ leaves
independent columns and deleting row $v$ preserves that independence,
because the omitted row is the sum of the remaining rows. If the
rank is smaller, all the $(t-1)$-minors vanish.

For $h\equiv1\pmod8$, restrict the kernel of $(A_h\mid z_h)$ to the
slice with the $v$ coordinate zero. Its triviality is equivalent
to the full kernel being the required line, since adding the
all-ones odd-prime vector puts any vector in the slice. The slice
is the kernel of the square matrix $(A_h^{(v)}\mid z_h)$.

## Depends on

- [The matrices and Legendre bits](../kummer/system.md)
- [The genus class number](../../../../redei/genus-class-number.md)

## Proof depends on

- [Rédei's theorem on the 4-rank](../../../../redei/four-rank/redei-theorem.md)
- [Quadratic reciprocity in residue bits](../../../../route-k/reciprocity-bits.md)

## Sources

- [The two minors in (2.5)](https://arxiv.org/html/2611.16130v2#S2.p20.1)
- [The deletions and the empty-minor convention](https://arxiv.org/html/2611.16130v2#S2.p20.2)
- [Stevenhagen, Rédei reciprocity, governing fields and negative Pell, Theorem 3.1 and (16)](https://arxiv.org/html/2611.16130v2#bib.bibx31)
