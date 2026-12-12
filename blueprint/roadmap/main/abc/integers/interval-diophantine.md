# The short-interval relation is Diophantine

For every fixed integer $C_0>1$, $T_{C_0}$ is Diophantine over
$\mathbb Q$.

**Proof sketch.** Section 6 uses DPRM on the indices. For this
specific application, compile the verified register program to a
polynomial with natural inputs and witnesses using the packed-history
theorem. Signed indices are differences of natural inputs.
Inside the model of $\mathbb Z$, encode the natural inputs and
witnesses by sums of four integer squares. Transport the addition,
multiplication and constant equations to $\Gamma$. Finally
project to $(u,a,b)$ using the coordinate and norm relations.

## Depends on

- [The short-interval relation](interval-relation.md)

## Proof depends on

- [A decision program on the indices](interval-program.md)
- [The compiled circuit of a register machine](../../../compiler/natural/packed/register-machine-polynomial.md)
- [Lagrange's four-square theorem](../../../compiler/translation/lagrange-four-squares.md)
- [The Diophantine model of the integer ring](../squaring/integer-ring.md)

## Sources

- [The DPRM transfer at the start of §6](../../../../sources/bhargava-burungale.md#defining-the-actual-integers)
