# An integer polynomial equation for the membership system

For every fixed $C_0>1$, the membership criterion is equivalent
to the existence of a rational zero of an integer polynomial
whose free variable is $q$ and whose other variables are witnesses.

**Proof sketch.** Put the finite conjunction in a single variable block using
disjoint witness indices for its component formulas. Apply finite
equation compression and coefficient clearing. The same rational
tuples solve the resulting equation, so projection to $q$ gives
the same set.

## Depends on

- [The rational membership criterion](../criterion.md)

## Proof depends on

- [A finite polynomial system for the criterion](membership-system.md)
- [Sums of squares and products over the rationals](../../../../syntax/language/sum-of-squares-semantics.md)

## Sources

- [Theorem A](https://arxiv.org/html/2611.16130v2#Thmmaintheorem1)
- [The end of the proof of Theorem A](https://arxiv.org/html/2611.16130v2#S6.p4.3)
