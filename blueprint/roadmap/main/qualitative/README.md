# The qualitative targets

Produce one integer polynomial with finitely many rational witnesses
whose zero set projects onto $\mathbb Z\subset\mathbb Q$. Then prove
that no algorithm decides rational solvability of integer polynomials
of arbitrary input arity. Degree, witness-count and coefficient
bounds are separate milestones.
[Integer polynomial](integer-polynomial.md) · [Hilbert 10 reduction](hilbert-tenth.md)

## Shortest route with the existing Lean

Use the six-contact identity with *abc* at $\epsilon=1/31$, and
reuse the adjustable polynomial construction in
`nasqret/z-in-q-lean`. The latter keeps the existing
$\mathbb Q(\sqrt2)$ model and congruent-number pole construction.
Its height hypothesis has the same contact set, prime support and
exponent as the arithmetic bound here. This reduces the remaining
work on $\mathbb Z$ in $\mathbb Q$ to the height proof, integration
of the existing assembly, and the precise genus-sum rank supplier.
[Arithmetic bound](six-contact-height.md) · [Existing assembly](https://github.com/nasqret/z-in-q-lean/blob/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded/IntegerPolynomial.lean) · [Fork's prior audit](https://github.com/Deicyde/diophantine-z-q/issues/104)

| Route | Remaining work for the first theorem |
| --- | --- |
| Six-contact *abc* and the adjustable assembly | Prove the arithmetic bound. Build the existing qualitative assembly on its pinned kernel and connect the class-number positive-rank statement. Reuse its adjustable multiplication and precision cutoffs. [Six-contact proof](six-contact-height.md) · [Multiplication](https://github.com/nasqret/z-in-q-lean/blob/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded/QualitativeMultiplication.lean) · [Precision](https://github.com/nasqret/z-in-q-lean/blob/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded/QualitativePrecision.lean) |
| Bhargava–Burungale with *abc* | The split-sextic proof and rank strategy are mapped. The new curve over $\mathbb Q(\sqrt{13})$, local Gaussian squaring, and interval transfer still need Lean proofs. [Public proof graph](../abc/README.md) |
| The frozen manuscript target | Its height constant and compiler bounds are prescribed. The six-contact bound here uses an arbitrary uniform coefficient. [Frozen target](../../statements/frozen-target.md) · [Fixed height input](../../multiplication/certificate/six-contact-min.md) |
| Vojta with either contact set | The audited bounded-degree theorem implies the needed height estimate. A Lean adapter would need the genus-two model, Weil height comparison and discriminant calculation. The rational *abc* adapter uses integer arithmetic. [Vojta specialization](../../../sources/openai-diophantine-results.md#vojta-gives-both-contact-height-estimates) |

```mermaid
flowchart LR
  A["Rational abc at 1/31"] --> H["Six-contact height"]
  H --> Z["Qualitative definition of Z in Q"]
  R["Class-number genus sum implies positive rank"] --> Z
  Z --> Q["H10 over Q is undecidable"]
  I["Integer H10 is undecidable"] --> Q
```

## Lean milestones

The height proof, the positive-rank proof and the integer undecidability
input can proceed in parallel.

1. **Give the assembly its height input.** Prove the bound directly
   for the fork's `ratHeight` and `contactSupport Mult.S_mul`.
   For the multiplier $K$ from *abc*, use
   $2\log K+601+\log R_{S_{\rm mul}}$ as the real coefficient in
   `ZOverQ.Qualitative.UniformHeight`. The existing proofs choose
   the needed natural cutoff. Start with the standalone `bounded`
   package at commit `de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6`.
   It uses the same Lean 4.35.0 and Mathlib revision as the fork,
   with the older Route K kernel pinned at `2358394558aafae202a1ce6d3bd1b536b79ad3d0`.
   Build the exact assembly and audit its imports and axioms before
   integrating the reusable slice with current main.
   [Height proof](six-contact-height.md) · [Package pin](https://github.com/nasqret/z-in-q-lean/blob/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded/lake-manifest.json)

   Lean checks the degree-twelve identity, the size lower bound for
   $G_h$, and the common-divisor bound for $F_h$ and $G_h$. The next
   steps form the primitive positive triple and estimate its radical
   using the odd prime support.
   [Checked forms](https://github.com/Deicyde/diophantine-z-q/blob/108d7348fe3cca873879fa20eee25229318e48df/ZInQKernel/Abc/SixContact.lean)

2. **Supply the narrow rank statement.** The theorem
   `ZOverQ.Qualitative.integer_polynomial_of_height_and_rank` consumes
   `RouteK.Rank.CertifiedRankTYZClRk` through the existing
   `pole_of_class_sum` deduction. The odd class-number genus sum
   and its positive-rank conclusion match the published genus-point
   argument already mapped for Bhargava–Burungale. Reuse that
   statement and construction once, and expose it as an explicit
   premise of the first assembled milestone until the proof is checked.
   [Assembly theorem](integer-polynomial.md) · [Existing rank interface](../../rank/certified-rank-tyz-cl-rk.md) · [Direct genus-point argument](../abc/square-denominators/genus-point/positive-rank.md)

3. **Supply integer H10.** The Lean reduction takes existence of any
   polynomial satisfying `DefinesIntegers` and noncomputability of
   `IntCodeSolvable`. Obtain the latter from DPRM on the same total
   polynomial codes, representing natural witnesses as sums of four
   integer squares.
   [Reduction and statement](hilbert-tenth.md) · [Integer H10 input](integer-undecidability.md) · [Lean reduction](https://github.com/Deicyde/diophantine-z-q/blob/108d7348fe3cca873879fa20eee25229318e48df/ZInQKernel/Contrib/H10Reduction.lean)

4. **Use the narrow OpenAI import.** The hosted check built
   `ABC.Main` and verified the uniform inequality's axioms on
   OpenAI's pin. Integrate that particular theorem at $1/31$ with
   the fork's radical convention and check the resulting endpoints
   on the chosen common pin. The first conditional theorem can be
   checked with the *abc* premise while that import is adapted.
   [Results, pins and audit](../../../sources/openai-diophantine-results.md)
