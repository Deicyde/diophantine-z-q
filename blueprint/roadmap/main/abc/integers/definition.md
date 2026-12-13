# The integers are Diophantine over the rationals under abc

Assuming the uniform *abc* bound at $\epsilon=1/31$, there exist
a finite number $r$ and a polynomial $P\in\mathbb Z[X,W_1,\ldots,W_r]$
such that for every $q\in\mathbb Q$,
$$q\in\mathbb Z\quad\Longleftrightarrow\quad
\exists w\in\mathbb Q^r,\ P(q,w)=0.$$

**Proof sketch.** Choose $C_0>1$ from the membership equivalence and take the
integer polynomial for that criterion. The first Lean assembly
can take the paired twist-point statement as a second explicit premise.
The intended result uses the *abc* premise once the twist-point
statement and the other proof obligations are supplied.

## Depends on

- [The instance of abc](../height/abc-bound.md)

## Proof depends on

- [The membership equivalence for one interval constant](polynomial/criterion-equivalence.md)
- [An integer polynomial for the criterion](polynomial/integer-polynomial.md)

## Sources

- [Theorem A](https://arxiv.org/html/2611.16130v2#Thmmaintheorem1)
- [The end of the proof of Theorem A](https://arxiv.org/html/2611.16130v2#S6.p4.3)
