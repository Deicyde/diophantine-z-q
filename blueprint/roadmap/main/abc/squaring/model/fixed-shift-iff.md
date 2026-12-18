# A fixed multiplier makes the shifted tests equivalent to squaring

There is a single integer $m_0\ge1$, independent of the input points, such that
$$T_{m_0}(P_1,P_2)\quad\Longleftrightarrow\quad n_1^2=n_2$$
for all $P_j=[n_j]P_0$. Take $m_0$ from soundness. Lemma 5.6 gives completeness at that same multiplier since its common-shift construction works for any of the fixed positive multipliers.

## Depends on

- [The five simultaneous norm tests](../soundness/five-tests.md)

## Proof depends on

- [Five shifted tests force an index square](../five-tests-soundness.md)
- [Index squaring supplies five shifted tests](../five-tests-witnesses.md)

## Sources

- [Fixing m₀ once for all inputs](https://arxiv.org/html/2611.16130v2#S5.SS3.p4.1)
- [Proof of the equivalence in Proposition 5.1](https://arxiv.org/html/2611.16130v2#S5.SS4.p5.1)
