# The Diophantine relation of accepted point pairs

The set of pairs $(P,P')$ of points of $\Gamma$ with nonzero indices
and meeting the conditions of $T_{C_0}$ is Diophantine in
their rational point coordinates.

**Proof sketch.** Introduce natural model points for the four signed parts and
for every witness of the compiled polynomial. Enforce the differences
with the addition graphs and the polynomial equation with the
evaluation graph. In one direction, read off the unique integer
indices of a solution and apply the compiler equivalence. In the
other, choose signed parts and use acceptance to obtain natural
witnesses, lifting all of them by the index map.

## Depends on

- [The short-interval relation](../interval-relation.md)

## Proof depends on

- [The natural-witness acceptance polynomial](acceptance-polynomial.md)
- [The natural index relation](natural-indices.md)
- [Signed differences](signed-indices.md)
- [Polynomial evaluation in the model](polynomial-evaluation.md)

## Sources

- [From a decidable relation on indices to T in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
