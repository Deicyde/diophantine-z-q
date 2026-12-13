# The class-7 coefficient of the TYZ genus-point congruence is the genus sum

For $\beta'$ in the TYZ genus-point setting, there are
$C\in\mathbb Z[i]$, $B_7\in\mathbb Z$ and $U\in A(H_D')$ with
$$(1+\beta')P(D)=C\,\tau((1-i)/2)+B_7\,\tau(1/2)+2(1+\beta')U,$$
where $B_7\bmod2=T^{\rm Cl}_{5b}(D)$.

**Proof sketch.** Expand the public genus-point recursion in §3.1,
using the units of Theorem 3.3 and the class-number convolution in
Lemma 2.9 and Proposition 2.3.

### Partition weights for the lower residues

For squarefree $m\equiv1,3\pmod8$, let $\Lambda(m)$ be the sum of
products of genus class numbers over partitions of the prime support
of $m$ into blocks of residue $1$, with one block of residue $3$ when
$m\equiv3$. Set $\Lambda(1)=1$. Theorem 1.1 supplies integrality and the base
parity for $\mathcal L(1)$. The convolution, reduced modulo two,
expresses $\mathcal L(m)$ as $g(m)$ plus the sum of
$\mathcal L(d_1)\mathcal L(d_2)$ over its nontrivial two-factor
splittings. When $m\equiv1$ these are unordered splits into two
residue-$1$ factors. When $m\equiv3$ the two factors have residues
$3$ and $1$, respectively. By induction, a partition with $b>1$
blocks occurs $2^{b-1}-1$ times in this sum in either case. For
residue $1$ count unordered splits of the blocks into two nonempty
groups. For residue $3$ choose the nonempty group away from the
residue-$3$ block. Each count is odd. The term $g(m)$ accounts for
the one-block partition, giving $\mathcal L(m)\equiv\Lambda(m)$.

### Coefficients in the genus-point recursion

Unwind the recursion along decreasing divisor chains from $D$ to $e$.
For $D\equiv5$ the terminal divisor $e$ has residue $5$ or $7$. Each
quotient in the chain has residue $1$ or $3$. For a chain with $s$
quotients of residue $3$, the product of the units is
$i^{\lfloor s/2\rfloor}$ modulo $2\mathbb Z[i]$. Every second
residue-$3$ quotient steps from residue $7$ to $5$ and contributes
$i$, and the other steps contribute $1$.

Replace each $\mathcal L$ in the chain weight by the partition sum
$\Lambda$. An expanded term is a partition of the prime support of
$D/e$ into blocks of residues $1$ and $3$, together with an ordered
grouping of those blocks. Each group contains at most one residue-$3$
block. With two or more residue-$3$ blocks, exchange the positions
of the groups containing two fixed such blocks. This gives a free
involution preserving the weight and the unit. With at most one such
block, all ordered groupings are allowed. Their number $a(b)$ for
$b$ blocks is odd by $a(0)=1$ and
$a(b)=\sum_{j=1}^b\binom bj a(b-j)\equiv2^b-1\pmod2$.
Thus the coefficient of $Z(e)$ is $\Lambda(D/e)$ modulo two.
For $e\equiv7$ the surviving partitions have exactly one residue-$3$
block. For $e\equiv5$ they have zero such blocks.

### Extracting the class-7 coefficient

Apply $1+\beta'$, which commutes with the Gaussian action, and use
Lemma 3.21 on the genus-point terms. The residue-$5$ terms go into
$C\,\tau((1-i)/2)$ because
$\tau(1)=(1+i)\tau((1-i)/2)$. Each residue-$7$ divisor contributes
$g(e)\Lambda(D/e)$ to the parity of $B_7$. The divisor $e$ is the
distinguished residue-$7$ block and the one residue-$3$ block of
$D/e$ is distinguished by its residue. The remaining blocks are
unordered, giving the sum in (2.4).

## Depends on

- [The TYZ genus-point setting](setting.md)
- [The class-number genus sum](../../../../redei/class-number-genus-sum.md)

## Proof depends on

- [The Artin action](artin-action.md)
- [The factorization form of the genus sum](../genus-sum/factor-partitions.md)

## Sources

- [Tian–Yuan–Zhang Theorem 1.1, Proposition 2.3, Lemma 2.9, Theorem 3.3, the recursion in §3.1 and Lemma 3.21(1), (4)](https://arxiv.org/abs/1411.4728v1)
- [The preprint's identification of the second bracket](https://arxiv.org/html/2611.16130v2#S2.p18.3)
