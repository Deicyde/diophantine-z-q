# A quartic defining the integers over the rationals under abc

Assuming the same *abc* bound, the integer polynomial in the
Diophantine definition can be chosen of total degree at most four.

**Proof sketch.** Use arithmetic circuit intermediates for the
input polynomial, adjoining equations of degree at most two for
each addition and multiplication. Enforce zero at the output.
Use a sum of squares of the resulting equations. Every circuit
value has a rational witness when the original equation holds,
and the intermediate equations force those values.

## Depends on

- [The instance of abc](../height/abc-bound.md)

## Proof depends on

- [The conditional Diophantine definition](definition.md)

## Sources

- [Corollary 1.2(2) and Remark 6.1](../../../../sources/bhargava-burungale.md#defining-the-actual-integers)
