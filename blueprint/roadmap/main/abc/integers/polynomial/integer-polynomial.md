# An integer polynomial equation for the membership system

For every fixed $C_0>1$, the membership criterion is equivalent
to the existence of a rational zero of an integer polynomial
whose free variable is $q$ and whose other variables are witnesses.

**Proof sketch.** Place the equation polynomials in a common variable block,
renaming each private witness block to disjoint indices. For equations
$F_i=0$, their conjunction is equivalent over $\mathbb Q$ to
$\sum_i F_i^2=0$ by nonnegativity of rational squares. Multiply this sum
by the product of the positive denominators of its finitely many
coefficients to get an integer polynomial with the same zeros.
Project to $q$ by retaining all witness variables as existential.

## Depends on

- [The rational membership criterion](../criterion.md)

## Proof depends on

- [A finite polynomial system for the criterion](membership-system.md)

## Sources

- [Rational equations in the notation section](https://arxiv.org/html/2611.16130v2#S1.SSx1.p1.1)
- [End of the proof of Theorem A](https://arxiv.org/html/2611.16130v2#S6.p4.3)
- [Generic equation compression and coefficient clearing in Lean](https://github.com/Deicyde/diophantine-z-q/blob/17a0285917528c45373becd3dfe4ce3f2f9807a0/lean/ZInQ/EquationCompression.lean#L277-L286)
