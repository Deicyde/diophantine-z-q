# The Kummer injection for a congruent-number twist

For a positive squarefree $D\equiv5\bmod8$, use $E_D:y^2=x^3-D^2x$.
Index vectors by the primes dividing $D$. Over $\mathbb F_2$ use
$A_{pq}=[q/p]$ for $p\ne q$, $A\mathbf1=0$, $y_p=[-1/p]$, and
$z_p=[2/p]$, with brackets denoting the nonsquare bit and $D_y,D_z$
the corresponding diagonal matrices. Then
$E_D(\mathbb Q)/(2E_D(\mathbb Q)+E_D[2])$ injects into the solutions of

$$Aa=D_yb,\qquad Ab=D_yb+D_za.$$

A nonzero class with vector $(a,b)$ has a rational point representative
with $x$-coordinate in $\bigl(\prod_{a_p=1}p\bigr)\mathbb Q^{\times2}$
and $y\ne0$.

**Proof sketch.** Apply the Kummer map $(x,x-D)$, with the values at
two-torsion, and normalize modulo that torsion by the sign of the first
coordinate and the valuation parity at $2$ of the second.
Read the two squareclasses from the support at $D$ and the local
conditions at each $p\mid D$. Prove the coordinate change from the
existing congruent-number Selmer pair. This direction only needs the
injection for rational points.

## Depends on

None.

## Proof depends on

- [The congruent-number Kummer map](../../../selmer/kummer-map.md)
- [The congruent-number 2-Selmer group](../../../selmer/selmer-group.md)

## Sources

- [Rational-point part of Lemma 2.4](../../../../sources/bhargava-burungale.md#square-denominators)
