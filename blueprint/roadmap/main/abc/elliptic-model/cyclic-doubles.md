# The infinite cyclic group of doubles

The curve over $F$ has rank one and $E(F)_{\mathrm{tors}}=E[2]$.
Consequently $\Gamma$ is infinite cyclic. For a generator $P_0$,
$n\mapsto[n]P_0$ is a bijection from $\mathbb Z$ to $\Gamma$.
Membership in $\Gamma$ and the graph of its group law are
Diophantine over $\mathbb Q$ in the rational point coordinates.

**Proof sketch.** Finite generation, the rank calculation and the
torsion calculation give $E(F)\simeq\mathbb Z\oplus E[2]$. Its doubling
image is infinite cyclic because doubling kills the torsion summand
and has image $2\mathbb Z$ in the free summand. Either generator gives
the stated bijection. The point-code construction gives the required
Diophantine relations.

## Depends on

- [The curve and its rational coordinates](curve.md)

## Proof depends on

- [Rank one by the two-isogeny descent](descent/rank.md)
- [The full torsion subgroup](descent/torsion.md)
- [Diophantine membership and addition for doubles](coordinates/diophantine-doubles.md)

## Sources

- [Lemma 4.1](../../../../sources/bhargava-burungale.md#curve-and-approximation)
- [Lemma 4.1, statement](https://arxiv.org/html/2611.16130v2#S4.Thmtheorem1.p1.1)
- [§4, the choice of the generator](https://arxiv.org/html/2611.16130v2#S4.p6.1)
