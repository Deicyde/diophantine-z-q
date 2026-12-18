# OpenAI's December 12 results and the Z-in-Q proof

The December 12 release is pinned at `0a7d702ba75db81ba09de7600adeefcd637588c1`.
The fork's hosted build compiled `ABC.Main`, `ABC.Effective.Main` and
`Vojta.Main` on Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
All twelve printed theorem axiom lists contained only `propext`,
`Classical.choice` and `Quot.sound`. The log records zero sorry warnings
for both builds. The fork uses Lean 4.35.0 with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The import and the statements
specialized for this project still need a check on compatible pins.
[Release history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026) · [Family 383](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md) · [Build and axiom log](https://github.com/Deicyde/diophantine-z-q/actions/runs/49036180070/job/150831450996)

## The abc supplier

`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` gives, for each
$\epsilon>0$, a uniform multiplier for coprime positive integer
triples. At $\epsilon=1/31$ it supplies the premise of both arithmetic
height proofs. The adapter only has to identify the radical conventions
and the positive coprime triple hypotheses, and convert the strict
inequality to the weak inequality used here. Start with the
`ABC.Main` import closure on compatible pins.
[Uniform bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean) · [Split-sextic argument](../roadmap/main/abc/height/README.md) · [Six-contact argument](../roadmap/main/qualitative/six-contact-height.md)

`OAI.NumberTheory.ABC.Effective.explicit_abc_bound` also supplies that
premise. Its explicit multiplier is `cutoff δ`. The qualitative
theorems use existence of a multiplier, so the optimal-multiplier
search is unnecessary. At $\delta=1/31$, the cutoff is
$K=3^{2^{d^3}}$ with $d=2^{2^{105600000}}$ the digit count.
The manuscript's syntax bounds give
$\log_2 H_6(D)<D^7<2^{2^{9013}}$. Thus $\log K>H_6(D)$,
and the coefficient from the six-contact calculation with this
cutoff exceeds the fixed coefficient. The qualitative assembly
can choose its precision from the coefficient it receives.
[Effective bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean) · [Cutoff definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean) · [Manuscript bounds](https://github.com/Deicyde/diophantine-z-q/blob/c7021c5d204b4a3453be6abfdf9b69d1acb0d9af/diophantine_zq.tex#L6352-L6360)

## Vojta gives both contact-height estimates

Use `OAI.NumberTheory.Vojta.truncated_height_inequality` on the smooth
projective model $C$ of $y^2=F(x)$, with $F$ either of the two split
sextics. Take base field $\mathbb Q$, degree limit $2$, and empty
boundary. The resulting genus-two curve has canonical bundle
$x^*\mathcal O(1)$ for its double cover $x:C\to\mathbb P^1$.
Use the height $h(x(P))$ for both Weil heights up to bounded terms
absorbed into the final constant, and take $\epsilon=1/2$. The
truncated count for the empty boundary vanishes.
Off the proper closed exceptional set this gives
$$\tfrac12 h(x(P))\le d(P)+C_0,$$
where $d(P)$ is the normalized logarithmic discriminant of the
field of definition. The exceptional set on a proper integral curve
is finite, so its finite set of relevant heights can be absorbed in
the constant.
[Truncated Vojta theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean) · [Formal statement and definitions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TruncatedVojta.lean)

For rational $x$ away from the roots, choose
$P=(x,\sqrt{F(x)})$. Write $F(x)=d s^2$ with $d$ a squarefree integer.
Negative valuations of either monic split sextic are even, because a
denominator prime gives the same negative valuation on each of its
six factors. Outside the cutoff primes the primes dividing $d$ are
therefore in the odd support $M$. It follows that $|d|\le R_S M$,
and the quadratic discriminant has absolute value at most $4|d|$.
The rational case has discriminant one. Hence $h(x)\le C_1+\log M$
for a constant $C_1$. This supplies the qualitative height input for
either route. A Lean specialization needs the smooth projective
double cover, its canonical height comparison and the quadratic
discriminant identities. The rational *abc* proofs reach the needed
estimates using integer arithmetic and the explicit identities.
[Six-contact argument](../roadmap/main/qualitative/six-contact-height.md) · [Split-sextic argument](../roadmap/main/abc/height/README.md)

Here the height is a Weil height of the canonical bundle of $C$.
The elliptic canonical height used in squaring is a separate input.
Strong Bombieri–Lang gives finiteness results, and the effective Vojta
solver additionally addresses computing the exceptional set and
additive constant. The qualitative contact estimates only require
the displayed bounded-degree inequality and existence of constants.
[Verified Vojta endpoints](https://github.com/Deicyde/diophantine-z-q/actions/runs/49036180070/job/150831450996) · [Effective solver statements](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveVojta.lean)

## Other results and the rank step

The earlier pointwise $2^\infty$-Selmer converse for curves with rational
two-torsion is relevant to prescribed rational points. It needs the
corank computation and a Kummer-surjectivity argument for each required
twist. The rank assertion is separate from the December height results.
OpenAI's October H10 paper obtains undecidability from a Diophantine
integer model. The project also needs a definition of the actual
integer subset of $\mathbb Q$.
[Pointwise converse](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/paper.pdf) · [October H10 paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf)

Higher-dimensional *abc* and effective Zilber–Pink address exceptional
loci different from the one-dimensional contact calculation. Extended
RH can give quantitative prime-distribution estimates. The arithmetic
progression step here already has a dense Green–Tao supplier and uses
a translated progression of primes, which needs more than a bound on
individual primes in a residue class.
[December results](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026) · [Prime-shift proof](../roadmap/main/abc/squaring/primes/long-progression.md)
