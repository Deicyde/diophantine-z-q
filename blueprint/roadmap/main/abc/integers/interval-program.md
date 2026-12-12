# A decision program for the short intervals on indices

Fix $C_0>1$ and a generator $P_0$ of $\Gamma$. There is a valid
register program accepting a tuple of natural numbers
$(n^+,n^-,m^+,m^-)$ precisely when the nonzero indices
$n=n^+-n^-$, $m=m^+-m^-$ meet the conditions on
$([n]P_0,[m]P_0)$ in $T_{C_0}$.

**Proof sketch.** Write the fixed generator coordinates as rational
constants. Compute multiples using the exact group law in
$F=\mathbb Q(\sqrt{13})$, including negative indices and the identity.
Reduce the computed rational $u$ to obtain its positive denominator
and absolute numerator. Test $a(P')\le\lfloor b(P')\rfloor$ and the
length inequality by integer arithmetic. Implement these operations
in the structured register language, prove the decision specification
for all signed input pairs, and use the lowering theorem to obtain
the accepting primitive program. This supplies the computation
used in the preprint's application of DPRM.

## Depends on

- [The short-interval relation](interval-relation.md)
- [The infinite cyclic group of doubles](../elliptic-model/cyclic-doubles.md)

## Proof depends on

- [Correctness of lowering to primitive programs](../../../compiler/natural/programs/lowering-correct.md)

## Sources

- [Decidability on the indices in §6](../../../../sources/bhargava-burungale.md#defining-the-actual-integers)
