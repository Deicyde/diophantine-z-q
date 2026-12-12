# The infinite cyclic group of doubles

The curve over $F$ has rank one and $E(F)_{\mathrm{tors}}=E[2]$.
Consequently $\Gamma$ is infinite cyclic. For a generator $P_0$,
$n\mapsto[n]P_0$ is a bijection from $\mathbb Z$ to $\Gamma$.
Membership in $\Gamma$ and the graph of its group law are
Diophantine over $\mathbb Q$ in the rational point coordinates.

**Proof sketch.** Prove class number one using the Minkowski bound
and determine the unit squareclasses from the signs of $-1,d+1$.
The two isogeny descent images for coefficients $-d^2,4d^2$ have
orders $8,1$. For the first image, use the classes of $-1,d+1,d$,
including the point $(d+1,d+2)$. For the second, use positivity,
valuation support at $2,(d)$ and the square condition at $(d)$
from Hensel's lemma. The rank identity gives rank one. At $(1-d)$
the reduction has four points and the formal kernel is torsion-free.
Combine finite generation and the torsion calculation to obtain the
cyclic group. Encode the cases of the group and doubling laws over
the two rational coordinates of $F$, including $O$.

## Depends on

- [The curve and its rational coordinates](curve.md)

## Sources

- [Lemma 4.1](../../../../sources/bhargava-burungale.md#curve-and-approximation)
