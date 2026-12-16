# Computing a signed multiple of the fixed generator

For a fixed generator $P_0$ of $\Gamma$ there is a total register
routine computing the point code for $[n]P_0$ from a signed integer $n$.

**Proof sketch.** Store the rational components of $P_0$ as constants.
Initialize the point at $O$, add $P_0$ once per loop iteration and
prove that the value after $k$ iterations is $[k]P_0$.
Stop at $k=|n|$ and negate when $n<0$. The remaining count
decreases at each iteration.

## Depends on

- [The infinite cyclic group of doubles](../../elliptic-model/cyclic-doubles.md)

## Proof depends on

- [Exact point operations](point-operations.md)
- [Signed integer register routines](../../../../compiler/natural/programs/ir-integer-routines.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
