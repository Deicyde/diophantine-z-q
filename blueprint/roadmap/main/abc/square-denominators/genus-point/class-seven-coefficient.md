# The class-7 coefficient of the TYZ genus-point congruence is the genus sum

For $\beta'$ in the TYZ genus-point setting, the genus-point
congruence has the following form. There are $C\in\mathbb Z[i]$,
$B_7\in\mathbb Z$, and $U\in A(H_D')$ with
$$(1+\beta')P(D)=C\,\tau((1-i)/2)+B_7\,\tau(1/2)+2(1+\beta')U,$$
where $B_7\bmod2=T^{\rm Cl}_{5b}(D)$.

**Proof sketch.** Apply $1+\beta'$ to the recursion expanded modulo
$2$ in TYZ Proposition 3.4 and use Lemma 3.21. The class-5 terms go
into the coefficient $C$, since $(1+i)\tau((1-i)/2)=\tau(1)$.
In the class-7 terms the product of all
factors has residue $5$, so the distinguished next factor has
residue $3$ and is greater than $1$. Lemma 3.21(4) adds the factor
$g(d_0)$ to the class-7 terms. The units in these terms are $\pm1$,
which preserve the parity of the coefficient. The trailing factors
of residue $1$ are unordered in this expansion, giving one term
per partition in (2.4). The ordering convention is used in the
proof of the expansion and is implicit in the statement of
Proposition 3.4. The previous repository derivation supplies the
partition expansion directly from the recursion.

## Depends on

- [The TYZ genus-point setting](setting.md)
- [The class-number genus sum](../../../../redei/class-number-genus-sum.md)

## Proof depends on

- [The Artin action](artin-action.md)
- [The factorization form of the genus sum](../genus-sum/factor-partitions.md)

## Sources

- [Tian–Yuan–Zhang Proposition 3.4, Lemma 3.21(1), (4) and proof of Theorem 3.5(2), p. 760](https://arxiv.org/abs/1411.4728v1)
- [Existing source reading, §2.2 F1 and §4.3](https://github.com/Deicyde/diophantine-z-q/blob/17a0285917528c45373becd3dfe4ce3f2f9807a0/docs/research/nt-tyz.md#22-the-facts-the-proof-leaves-implicit)
- [The preprint's identification of the second bracket](https://arxiv.org/html/2611.16130v2#S2.p18.3)
