# Reuse for the split-sextic height estimate

The fork's Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`
contains `Nat.radical_eq_prod_primeFactors` and
`Int.radical_eq_prod_primeFactors` in `Mathlib/RingTheory/Radical/NatInt.lean`.
Use the finite prime-factor products for the support and the integer powers
31 and 32 for the main inequality. Pass to real logarithms only after
establishing the bound on the maximum of the numerator and denominator.

The external candidate `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
at `0a7d702ba75db81ba09de7600adeefcd637588c1` gives a positive coprime bound
with real exponent. Its Lean 4.34.1 and Mathlib pins differ from the fork's.
Before using it to discharge the premise, check the target declaration
on compatible pins and inspect `#print axioms`.
