# The integers are Diophantine over the rationals under abc

Assuming the uniform *abc* bound at $\epsilon=1/31$, there
exist a finite number $r$ and a polynomial $P\in\mathbb Z[X,W_1,\ldots,W_r]$
such that for every $q\in\mathbb Q$,

$$q\in\mathbb Z\quad\Longleftrightarrow\quad
\exists w\in\mathbb Q^r,\ P(q,w)=0.$$

**Proof sketch.** Choose the constant $C_0$ using the sextic
height bound. Combine the two implications of the membership
criterion. The interval relation is Diophantine. Encode
$a\le q\le b$ by sums of rational squares and project the
finite system to $q$. Clear coefficient denominators and take
a sum of squares of the equations to obtain an integer polynomial.

The first Lean assembly can take the paired twist-point
statement as a second explicit premise. The intended conditional
theorem has the stated *abc* premise once the twist-point statement
and the other proof obligations in the dependency graph are supplied.

## Depends on

- [The instance of abc](../height/abc-bound.md)

## Proof depends on

- [The short-interval relation is Diophantine](interval-diophantine.md)
- [A short interval and a square denominator force integrality](membership-soundness.md)
- [An integer supplies the witnesses](membership-witnesses.md)
- [The split-sextic height estimate](../height/split-sextic-height.md)
- [Lagrange's four-square theorem](../../../compiler/translation/lagrange-four-squares.md)

## Sources

- [Theorem A and the construction in §6](../../../../sources/bhargava-burungale.md#defining-the-actual-integers)
