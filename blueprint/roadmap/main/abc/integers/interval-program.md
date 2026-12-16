# A decision program for the short intervals on indices

Fix $C_0>1$ and a generator $P_0$ of $\Gamma$. There is a valid
primitive register program accepting a tuple of natural numbers
$(n^+,n^-,m^+,m^-)$ precisely when the nonzero indices
$n=n^+-n^-$, $m=m^+-m^-$ meet the conditions on
$([n]P_0,[m]P_0)$ in $T_{C_0}$.

**Proof sketch.** Lower the ideal decision procedure to a primitive program.
The lowering theorem identifies the exact accepting inputs and
provides a valid program with at least the four input registers.

## Depends on

- [The short-interval relation](interval-relation.md)
- [The infinite cyclic group of doubles](../elliptic-model/cyclic-doubles.md)

## Proof depends on

- [The decision procedure in the ideal language](decidability/test-program.md)
- [Correctness of lowering to primitive programs](../../../compiler/natural/programs/lowering-correct.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
