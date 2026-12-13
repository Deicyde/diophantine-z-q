# Exact rational operations in the register program

There are register routines for addition, subtraction, multiplication,
comparison, equality, and guarded inversion of a rational input.
They terminate and return exact values, with positive denominators
for rational outputs.

**Proof sketch.** For sums and comparisons use the cross products
$a_1 b_2$ and $a_2 b_1$ and positivity of $b_1b_2$. For
multiplication use $a_1a_2,b_1b_2$. To invert a nonzero
fraction, exchange numerator and denominator and move its sign
to the new numerator. Use disjoint temporary registers to retain
operand values until each result is formed.

## Depends on

- [Exact rational representation](rational-representation.md)

## Proof depends on

- [Signed integer register routines](../../../../compiler/natural/programs/ir-integer-routines.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
