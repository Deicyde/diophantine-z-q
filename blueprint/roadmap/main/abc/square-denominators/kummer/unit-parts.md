# The two translated unit parts give the descent rows

Fix $p\mid D$ and let $a,b\in\mathbb F_2^I$ in the descent system.
If $d(a)D^{a_p}(-1)^{b_p}$ and $d(b)D^{b_p}(-1)^{b_p}2^{a_p}$
are squares in $\mathbb Q_p^\times$, the $p$-rows of (2.2) hold.

**Proof sketch.** Dividing the first term by $p^{2a_p}$ leaves
$(-1)^{b_p}\prod_{q\ne p}q^{a_q+a_p}$, with the exponents interpreted
as integers before taking parity. Its residue has nonsquare bit
$y_pb_p+\sum_{q\ne p}[q/p](a_q+a_p)$. Dividing the second term by
$p^{2b_p}$ gives bit $y_pb_p+z_pa_p+\sum_{q\ne p}[q/p](b_q+b_p)$.
Both are zero, and the zero row sums identify the two sums with
$(Aa)_p$ and $(Ab)_p$.

## Depends on

- [The descent system (2.2)](system.md)

## Proof depends on

- [Squares in the p-adic numbers](../../../../selmer/padic-squares.md)

## Sources

- [Translated coordinates](https://arxiv.org/html/2611.16130v2#S2.p11.1)
- [The unit-part equations](https://arxiv.org/html/2611.16130v2#S2.p11.2)
