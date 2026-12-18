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

**Proof sketch.** The two normalization tests are homomorphisms on
squareclasses, so the normalized pairs form a subgroup. The Kummer
kernel and the unique normalization give an injection of the quotient
into that subgroup. The two normalized squareclasses are determined by
their prime valuation parity on the support at $D$. At each $p\mid D$,
the translated coordinates are local squares, so the two rows of
(2.2) follow. The pair $(1,1)$ gives the zero vector.

## Depends on

- [The descent system (2.2)](kummer/system.md)

## Proof depends on

- [Normalization modulo rational two-torsion](kummer/normalization.md)
- [The positive abscissa of a nontrivial normalized pair](kummer/positive-abscissa.md)
- [The pair of positive divisor representatives](kummer/divisor-support.md)
- [Translation at a prime of D](kummer/bad-prime-translation.md)
- [Local squares after translation](kummer/bad-prime-squares.md)
- [The two equations from the translated unit parts](kummer/unit-parts.md)

## Sources

- [Rational-point part of Lemma 2.4](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem4.p1.1)
- [The prescribed abscissa of the representative](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem4.p1.2)
