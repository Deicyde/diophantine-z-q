# Exact arithmetic in Q(√13) in the register program

With $(r,s)$ representing $r+s\sqrt{13}$, there are terminating
register routines for the field operations, equality, conjugation,
and norm in $F=\mathbb Q(\sqrt{13})$, with inversion guarded by
nonvanishing.

**Proof sketch.** Compare components for equality. Multiply by the rule
$(r,s)(t,w)=(rt+13sw,rw+st)$. The norm of $(r,s)$ is
$r^2-13s^2$, nonzero for a nonzero pair by the irrationality of
$\sqrt{13}$. Invert by dividing the conjugate $(r,-s)$ by that norm.
Evaluate each component by the rational routines.

## Depends on

- [The curve and its rational coordinates](../../elliptic-model/curve.md)
- [Exact rational representation](rational-representation.md)

## Proof depends on

- [Exact rational operations](rational-operations.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
