# The abc route following Bhargava and Burungale

This chapter maps a proof in Lean that $\mathbb Z$ is
Diophantine in $\mathbb Q$ from the classical *abc* bound at one fixed
exponent. The target is an integer polynomial with finitely many
existential variables. A second milestone obtains a quartic, with
the number of variables left existential. Elliot's frozen theorem has
a prescribed variable count and coefficient bounds of its own.
[Conditional target](integers/definition.md) · [Quartic](integers/quartic.md) · [Frozen target](../../statements/frozen-target.md)

The first qualitative milestone uses the same *abc* premise with the
existing six-contact assembly. [Qualitative definition and Hilbert 10](../qualitative/README.md)

The source is Bhargava and Burungale's public November 19 preprint,
arXiv:2611.16130v2. The December 10 Princeton listing is a talk with the
same title. The conditional route keeps the preprint's square-denominator
criterion, elliptic model, squaring tests and short intervals. It
supplies the conclusion of Proposition 3.1 by a project argument from
*abc*. That conclusion is used twice, in Lemma 5.5 and Theorem A.
[Source and section locators](../../../sources/bhargava-burungale.md) · [Proof-step index by arXiv paragraph](../../../sources/bhargava-burungale-proof-steps.md) · [Public sources for the conditional proof](../../../sources/bhargava-burungale.md#public-sources-for-the-conditional-route)

## Proof milestones

Each chapter links the individual claims, auxiliary identities and witness
constructions used in its proof. The articles record planned Lean work and
link existing prerequisites where their statements apply.

1. **Bound the split sextic.** Normalize a degree-eight triple
   built from a reduced fraction, bound its radical by the odd
   prime support, and apply *abc* at $\epsilon=1/31$. This yields
   $h(x)\le H M(x)^{24}$ with the preprint's cutoff $p>25$.
   [Sextic height](height/README.md)
2. **Prove the square-denominator criterion in both directions.**
   The valuation obstruction can be formalized independently.
   For the converse, construct the simultaneous twists with a
   prescribed Kummer class. Then derive the point-pair conclusion
   of Theorem 2.3 from the published genus-point calculation and the
   descent. Reuse the existing genus sum and Rédei formula.
   [Square denominators](square-denominators/README.md)
3. **Build the $\mathbb Q(\sqrt{13})$ model.** Certify rank one and
   the torsion subgroup, encode the group of doubles and its
   group law, and prove real density and finite-prime approximation
   for the coordinates used in the interval argument.
   [Elliptic model](elliptic-model/README.md)
4. **Define squaring.** Prove the local logarithm comparison and
   construct the Gaussian Frobenius witnesses. Read divisibility
   from the norm test. The height bound forces equality from five
   shifted tests. For the reverse implication, supply the shifts
   with a single progression of primes and apply the
   square-denominator converse. Polarization gives multiplication.
   [Index squaring](squaring/README.md)
5. **Transfer short intervals and define the integers.** Verify a
   register program for the decidable relation on the indices. Apply
   the published DPRM theorem to its natural acceptance set and interpret
   the resulting polynomial in the elliptic model. Prove soundness by comparing
   the denominator with the interval length, and completeness by
   constructing an interval and an equation witness for each integer.
   [Integers among rationals](integers/README.md)

```mermaid
flowchart TD
  A["abc at epsilon 1/31"] --> H["Split-sextic height"]
  K["Genus-point rank and paired descent"] --> W["Square-denominator witnesses"]
  E["Group of doubles over Q(sqrt(13))"] --> L["Local logarithm and Frobenius"]
  E --> Apx["Real and finite-prime approximation"]
  L --> S["Five tests imply squaring"]
  O["Square-denominator obstruction"] --> S
  H --> S
  L --> T["Squaring supplies five tests"]
  G["Dense prime progressions"] --> T
  W --> T
  S --> M["Diophantine integer ring on the curve"]
  T --> M
  M --> I["Diophantine interval relation"]
  C["Decidable index relation and DPRM"] --> I
  I --> Z["Diophantine definition in Q"]
  O --> F["Membership soundness"]
  H --> F
  W --> B["Integer witnesses"]
  Apx --> B
  F --> Z
  B --> Z
```

## Comparison with Elliot's manuscript

| Area | Existing development | Work for Bhargava–Burungale |
| --- | --- | --- |
| Target | The fixed polynomial bounds and manuscript assembly belong to the [frozen theorem](../main-theorem.md). | Prove the interval criterion for the rational input $q$. The construction yields a qualitative definition and a quartic with an unspecified number of variables. [Theorem A](integers/definition.md) |
| Height | Both arguments use logarithmic heights and exploit the support of odd valuations. Elliot's height input concerns the contact set $\{0,-15,-20,-24,-30,-60\}$ and its own modulus. [Manuscript height](../../height-input.md) | Use $\{\pm1,\pm3,\pm5\}$ and $M(x)$ in the preprint's two soundness arguments. The degree-eight identity supplies this bound directly. [Sextic estimate](height/split-sextic-height.md) |
| Denominators and points | Elliot's pole polynomial uses the curves $y^2=x(x-\ell)(x+3\ell)$ and his restricted converse, Theorem 5.3. The fork's congruent-number route supplies Kummer, Selmer and Rédei machinery for the $j=1728$ twists used here. [Pole completeness](../../pole-completeness-from-5-3/README.md) · [Congruent-number route](../../route-k/README.md) | Prove the quartic-factor criterion and produce points in the same squareclass on $E_n,E_{nk}$. Derive the positive-rank implication of (2.4) from the published TYZ recursion and reuse the existing genus sum. This derivation still needs a checked Lean proof. [Twist points](square-denominators/twist-points.md) · [Genus-point proof](square-denominators/genus-point/README.md) |
| Elliptic model | Both use doubles on $y^2=x^3-d^2x$. The manuscript's generator certificate is over $\mathbb Q(\sqrt2)$. The generic formal logarithm and rational height bounds are available. [Generator](../../model/README.md) · [Logarithm](../../multiplication/local/formal-logarithm.md) · [Rational heights](../../multiplication/soundness/rational-height-bounds.md) | Certify the new curve over $\mathbb Q(\sqrt{13})$ and prove its approximation properties. Use the Gaussian auxiliary points, the norm test and five shifts in §5. Prove the canonical-height comparison on the new curve with the new normalization. [Model](elliptic-model/cyclic-doubles.md) · [Local witnesses](squaring/local-witnesses.md) |
| Prime supply | Reuse the dense form of Green–Tao already formalized for the fork. [Dense prime progressions](../../route-ap/green-tao/dense-theorem.md) | Establish density in the class $17\bmod312$ and place the linear factors at the prescribed indices in one progression. [Prime shifts](squaring/prime-shifts.md) |
| Compilation | The generic packed-history theorem accepts any valid primitive register program. [Register-machine polynomial](../../compiler/natural/packed/register-machine-polynomial.md) | Apply the published DPRM theorem to the new short-interval decider. The generic compiler can supply that specialization in Lean. The rational equations use sums of squares and coefficient clearing. [Acceptance polynomial](integers/transfer/acceptance-polynomial.md) · [Equation compression](integers/polynomial/integer-polynomial.md) |

## First Lean checkpoints

- Prove the sextic estimate from the explicit *abc* premise. The proof
  uses integer polynomial identities, gcd and prime-factor inequalities,
  and a logarithm only at the end. The hosted build checked the
  OpenAI supplier on its own pin. Integrating it requires adapting
  the statement and imports to compatible pins.
  [Height proof](height/split-sextic-height.md) · [Supplier and audit](../../../sources/openai-diophantine-results.md#the-abc-supplier)
- Prove the valuation obstruction and the local squaring implication.
  Work on the twist-pair construction alongside them. The existing
  positive-rank statement gives the precise interface for that
  construction. Bhargava–Burungale give a direct genus-point
  derivation to check against the published source. [Obstruction](square-denominators/obstruction.md) · [Local conditions](squaring/local-lemma.md) · [Paired twists](square-denominators/paired-twists.md)
- Assemble Theorem A with the point-pair result as an explicit
  premise once the downstream proofs are in place. Discharge the
  point-pair premise through the paired descent and positive-rank
  implication to reach the intended *abc*-conditional result.
  [Target statement](integers/definition.md)
