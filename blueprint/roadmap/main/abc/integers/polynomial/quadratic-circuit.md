# Quadratic presentation by arithmetic circuit intermediates

Every finite system of rational polynomial equations has an equivalent
system of equations of degree at most two after adjoining finitely
many existential variables. The new equations can have integer
coefficients.

**Proof sketch.** Express each polynomial by a finite circuit of constants,
inputs, additions, and multiplications. Give each computed value a
fresh variable and impose $z=c$, $z=x+y$, or $z=xy$ as appropriate.
Require zero at the output of each equation. For any input, induction
on gate order forces each value, and the actual circuit values
supply witnesses when the outputs are zero. Clear the nonzero
coefficient denominators of each equation.

## Depends on

None.

## Sources

- [Corollary 1.2(2)](https://arxiv.org/html/2611.16130v2#S1.I1.i2.p1.1)
- [The quadratic-to-quartic conversion in §6](https://arxiv.org/html/2611.16130v2#S6.p6.1)
