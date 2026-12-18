# A Diophantine definition of the integers gives rational H10

Suppose there are $m\in\mathbb N$ and an integer polynomial
$\Phi(X,W_1,\ldots,W_m)$ such that its rational zero set projects
onto $\mathbb Z$ in the $X$ coordinate. Then integer solvability of
integer polynomials is computably many-one reducible to rational
solvability of integer polynomials. Undecidability of the integer
problem therefore gives undecidability of the rational problem.

**Proof sketch.** For an input polynomial $f(X_1,\ldots,X_n)$, give
each $X_i$ its own block of $m$ witnesses $W_i$. Output
$$f(X_1,\ldots,X_n)^2+\sum_{i=1}^n\Phi(X_i,W_i)^2.$$
Over $\mathbb Q$ a zero forces each summand to vanish. The conditions
on $\Phi$ force the original $X_i$ to be integers, so they solve the
integer problem. An integer solution extends to a rational zero by
choosing a witness block for each coordinate. Fix any finite code for
$\Phi$ and use renaming, copying and sum-of-squares compilation on
the input code. Thus one fixed compiler works for every input arity.

## Depends on

- [A qualitative integer polynomial](integer-polynomial.md)
- [Integer Hilbert 10 on the same codes](integer-undecidability.md)

## Sources

- [Bhargava–Burungale §6](https://arxiv.org/html/2611.16130v2#S6)
- [The generic Lean polynomial-code reduction](https://github.com/Deicyde/diophantine-z-q/blob/108d7348fe3cca873879fa20eee25229318e48df/ZInQKernel/Contrib/H10Reduction.lean)
