# Five shifted tests force an index square

Given the split-sextic height bound, there is a fixed $m_0\ge1$
such that the existence of a common $s$ satisfying all five tests
implies $n_2=n_1^2$.

**Proof sketch.** Suppose $\Delta=n_1^2-n_2\ne0$. Then
$h(s+\beta)\le HM(s+\beta)^{24}\le H|\Delta|$.
The test with $\beta=0$ bounds $h(s)$. Subtraction bounds each
rational coordinate of $x([m_0]P_j)$ and hence its absolute height
over $F$. Verify the height comparison
$h(x([m_0]P_j))=2m_0^2 n_j^2\widehat h(P_0)+O_E(1)$ uniformly,
with zero height at $O$. Since $\widehat h(P_0)>0$ and
$|\Delta|\le n_1^2+n_2^2$, a sufficiently large fixed $m_0$ gives
a contradiction.

## Depends on

- [The five norm tests](norm-test.md)

## Proof depends on

- [The split-sextic height estimate](../height/split-sextic-height.md)
- [The norm test forces divisibility](norm-divisibility.md)
- [Sum and quotient bounds for rational heights](../../../multiplication/soundness/rational-height-bounds.md)

## Sources

- [Lemma 5.5 and equation (5.9)](../../../../sources/bhargava-burungale.md#squaring-the-index)
