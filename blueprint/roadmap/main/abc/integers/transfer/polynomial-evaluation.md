# Polynomial evaluation inside the Diophantine ring model

For a fixed integer polynomial in finitely many variables, its
evaluation graph over integer indices is Diophantine on the
corresponding point codes of $\Gamma$.

**Proof sketch.** Each fixed coefficient $c$ is represented by the rational
code for $[c]P_0$. For each addition and multiplication introduce
a point witness and impose the corresponding graph relation. By
induction each witness has the specified index and evaluating the
polynomial supplies all witnesses. To impose a zero equation use
the identity code as the output.

## Depends on

- [The Diophantine model of the integer ring](../../squaring/integer-ring.md)

## Sources

- [From a decidable relation on indices to T in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
