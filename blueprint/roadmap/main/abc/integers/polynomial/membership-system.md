# A finite rational polynomial system for the membership criterion

For any fixed $C_0>1$, the membership criterion is equivalent to
the existence of rational witnesses for a finite system of rational
polynomial equations, with $q$ its only free variable.

**Proof sketch.** Take the equations for $(u,a,b)\in T_{C_0}$ and adjoin the
membership equation with $g=G(16q+8)$. Membership in $T_{C_0}$
implies $a\le b$. Use four further witnesses with
$(q-a)(b-q)=\sum_i w_i^2$. Existentially quantify all the
variables other than $q$. Reading off the witnesses verifies
each conjunct in reverse.

## Depends on

- [The rational membership criterion](../criterion.md)

## Proof depends on

- [The short-interval relation is Diophantine](../interval-diophantine.md)
- [Putting the interval inequalities in one product](interval-product.md)
- [Rational nonnegativity by four squares](rational-four-squares.md)

## Sources

- [Theorem A](https://arxiv.org/html/2611.16130v2#Thmmaintheorem1)
- [The end of the proof of Theorem A](https://arxiv.org/html/2611.16130v2#S6.p4.3)
