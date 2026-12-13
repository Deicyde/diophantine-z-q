# A terminating register routine for reducing a fraction

From a pair of integers representing $x$ with a positive
denominator, a register routine returns a reduced pair for $x$.

**Proof sketch.** Compute the gcd of $|a|,b$ by Euclidean remainders, using
the current second argument as a decreasing natural loop measure.
Divide both components by the resulting positive gcd. For $a=0$
the reduction gives $(0,1)$.

## Depends on

- [Exact rational representation](rational-representation.md)

## Proof depends on

- [Signed integer register routines](../../../../compiler/natural/programs/ir-integer-routines.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
