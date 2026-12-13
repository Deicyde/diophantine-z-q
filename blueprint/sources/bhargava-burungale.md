# Bhargava and Burungale's Diophantine definition

Manjul Bhargava and Ashay Burungale, *A Diophantine definition of ℤ in ℚ*,
arXiv:2611.16130v2, 19 November 2026. These locators use the public arXiv
version. Princeton advertised a talk with the same title on 10 December 2026.
[Preprint and version history](https://arxiv.org/abs/2611.16130v2) · [December talk](https://www.math.princeton.edu/events/diophantine-definition-z-q-2026-12-10t203000)

The proof-step index links each part of the conditional argument to its
arXiv paragraphs and detailed dependency chapter.
[Proof-step index](bhargava-burungale-proof-steps.md)

## Public sources for the conditional route

Section 1.2 credits OpenAI for the comparison with the conjugate
curve and discusses its pointwise 2-converse and modularity
arguments. The steps used here are given explicitly by
Bhargava–Burungale and the published inputs below.
[Relation to prior work](https://arxiv.org/html/2611.16130v2#S1.SS2.p2.1)

| Step | Proof used in the conditional route |
| --- | --- |
| Points in a prescribed squareclass | Build the two twists by explicit descent and prove positive rank with the published TYZ genus-point data. The roadmap expands the class-7 coefficient directly from the recursion, including its partition multiplicities. [§2 point conclusion](https://arxiv.org/html/2611.16130v2#S2.p25.1) · [Genus-point proof](../roadmap/main/abc/square-denominators/genus-point/README.md) |
| Split-sextic height | Apply the classical *abc* premise to the degree-eight identity. This gives Proposition 3.1's conclusion for both the squaring and the interval soundness proofs. [Height argument](../roadmap/main/abc/height/README.md) |
| Conjugate-curve comparison | The scaling in §4 is explicit. The two ratios in §5 use the formal logarithm and the reduction Frobenius, with the congruence calculation in (5.1)–(5.4). [Real scaling](https://arxiv.org/html/2611.16130v2#S4.p7.1) · [Local congruences and witnesses](../roadmap/main/abc/squaring/local/README.md) |
| Interval and quartic compilation | Apply the published DPRM theorem to acceptance on the four natural signed parts. The transfer uses the arithmetic graphs on the new curve. Rational sums of squares and coefficient clearing finish the polynomial. The repository's generic register-machine theorem can supply the acceptance step in Lean once the program is verified. [§6](https://arxiv.org/html/2611.16130v2#S6.p2.1) · [Acceptance polynomial](../roadmap/main/abc/integers/transfer/acceptance-polynomial.md) |

The proof prerequisite graph for Theorem A and the quartic uses
these routes. The comparison links in the roadmap give context
about Elliot's separate proof.
[Conditional proof graph](../roadmap/main/abc/README.md)

## The statement and the construction

Definition 1.1 specifies the short-interval relation $T_{C_0}$. Theorem A
defines $\mathbb Z$ inside $\mathbb Q$ by an existential formula. Corollary
1.2(2) compiles such a formula to a single quartic. The introduction fixes
the curve over $\mathbb Q(\sqrt{13})$, the norm $u(P)$ and the split sextic
$G(X)=(X^2-1)(X^2-9)(X^2-25)$.
[Introduction and Theorem A](https://arxiv.org/html/2611.16130v2#S1)

## Square denominators

Lemma 2.2 gives the valuation obstruction and the converse under an interval
condition and two conditions at 2. The converse uses only the rational-point
conclusion of Theorem 2.3. Lemma 2.4, equations (2.2)–(2.5), and the intervening
proof give the two-twist descent and genus-sum calculation.
[Lemma 2.2](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem2) · [Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem3) · [Lemma 2.4 and proof](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem4)

## Sextic height

Proposition 3.1 bounds the absolute logarithmic height by $HM(x)^{24}$.
Its argument uses quaternionic abelian surfaces and von Känel–Kret.
The roadmap adopts the conclusion and gives a project argument from *abc*.
The two consumers of the bound are Lemma 5.5 and the soundness half of Theorem A.
[Proposition 3.1](https://arxiv.org/html/2611.16130v2#S3.Thmtheorem1) · [Remark 3.3](https://arxiv.org/html/2611.16130v2#S3.Thmtheorem3)

## Curve and approximation

Lemma 4.1 proves the group of doubles infinite cyclic by a two-isogeny descent
and a torsion bound. Lemma 4.2 gives real density of the two coordinates used
as interval endpoints, a real bound on $u(P)$, and simultaneous approximation
at finitely many rational primes.
[Lemma 4.1](https://arxiv.org/html/2611.16130v2#S4.Thmtheorem1) · [Lemma 4.2](https://arxiv.org/html/2611.16130v2#S4.Thmtheorem2)

## Squaring the index

Lemma 5.2 treats the local implications in both directions. Definition 5.3
packages them into a rational existential test, and Lemma 5.4 extracts
divisibility. Lemma 5.5 proves agreement of the indices from five tests.
Lemma 5.6 constructs witnesses for equality via Green–Tao progressions.
Proposition 5.1 transports the integer ring to the group of doubles.
[§5 and Proposition 5.1](https://arxiv.org/html/2611.16130v2#S5) · [Local tests](https://arxiv.org/html/2611.16130v2#S5.SS1) · [Norm test and divisibility](https://arxiv.org/html/2611.16130v2#S5.SS2) · [Soundness](https://arxiv.org/html/2611.16130v2#S5.SS3) · [Completeness](https://arxiv.org/html/2611.16130v2#S5.SS4)

## Defining the actual integers

Section 6 applies Davis–Putnam–Robinson–Matiyasevich to the decidable interval
relation on the integer indices, then transfers the resulting formulas to the
elliptic model. The forward direction compares the height of $16q+8$ with the
length of the interval. The reverse direction constructs the square-denominator
and interval witnesses. Remark 6.1 leaves the size of the quadratic presentation
of the interval relation unspecified.
[§6](https://arxiv.org/html/2611.16130v2#S6) · [Remark 6.1](https://arxiv.org/html/2611.16130v2#S6.Thmtheorem1)

## Inputs to the conditional version

- **The classical *abc* bound over $\mathbb Q$.** Only the uniform coprime
  positive-integer bound at $\epsilon=1/31$ is needed. OpenAI's public Lean
  repository presents a candidate supplier of exactly this bound, via
  `abc.variants.lt_constant_mul`. That declaration has a separate toolchain
  and Mathlib pin. Its reuse in this project would require an import on this
  project's pin and a kernel and axiom audit of the imported theorem.
  [Pinned Lean source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean) · [Separate build workflow](https://github.com/Deicyde/diophantine-z-q/blob/5808a804e/.github/workflows/oai-abc-verify.yml)
- **The genus-point implication in (2.4).** The preprint derives the
  positive-rank conclusion from the opening tensor assertion of Tian–Yuan–Zhang
  Theorem 3.5, the proof of part (2), and Lemma 3.18. Smith's Table 2, row 5(b), is
  the locator for the sum. For squarefree $D$, the preprint's admissible
  factorizations are the partitions in the project's $T^{\rm Cl}_{5b}(D)$:
  nonempty prime blocks give factors greater than one, the $7$ and $3$
  residue classes distinguish two blocks, and the remaining blocks are
  unordered. The rank conclusion is the project's existing class-number
  positive-rank input. Reuse that type. The preprint gives a direct route
  through a nontorsion genus point, its isogeny image and twisting.
  The project's other derivation uses analytic order, central vanishing
  and a Gross–Zagier input. The roadmap's direct proof uses the
  published recursion, the Artin action and the torsion bound.
  Its positive-rank implication still needs a checked Lean proof.
  [BB's derivation](https://arxiv.org/html/2611.16130v2#S2.p18.3) · [Genus-point proof steps](../roadmap/main/abc/square-denominators/genus-point/README.md) · [Tian–Yuan–Zhang](https://arxiv.org/abs/1411.4728) · [Smith](https://arxiv.org/abs/1603.08479v2) · [Existing rank input](../roadmap/rank/certified-rank-tyz-cl-rk.md) · [Prior comparison in the fork](https://github.com/Deicyde/diophantine-z-q/blob/17a0285917528c45373becd3dfe4ce3f2f9807a0/docs/research/upstream-v22-mapping.md)
- **The other literature.** The local and global elliptic arguments
  use Silverman's *The Arithmetic of Elliptic Curves*, Chapters IV, V, VII,
  VIII and X. Section 2 cites Monsky's appendix to Heath-Brown for the
  2-descent and Rédei's formula for the class-group parity. Section 5.4 uses
  Green–Tao, Theorem 1.2. Section 6 uses Davis–Putnam–Robinson (1961)
  and Matiyasevich (1970) for the transfer of decidable relations.
  [References](https://arxiv.org/html/2611.16130v2#bib)
