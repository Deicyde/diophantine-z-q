# The bridge to openai/math

The main theorem is **`ZInQ.Bridge.headline : ZInQ.Headline`**. It states that the integers are exactly the
first coordinates of the rational zeros of a single polynomial with integer coefficients. The theorem has no
hypotheses. Its proof is in [`RootNumber/Sign.lean`](ZInQBridge/RootNumber/Sign.lean).

This directory is a separate Lake package. It combines the kernel sources with theorems from
[openai/math](https://github.com/openai/math) under Lean 4.34.1. To use the result after building the package,
import `ZInQBridge`.

```lean
import ZInQBridge

example : ZInQ.Headline := ZInQ.Bridge.headline
```

## Main declarations

```lean
-- The unconditional theorem and the sign calculation that completes its proof
theorem ZInQ.Bridge.headline : ZInQ.Headline
theorem ZInQ.Bridge.rootNumberNegOneCurves : ZInQ.Bridge.RootNumberNegOneCurves

-- Alternative implications from two forms of the Cassels–Tate input to Lemma 5.4
theorem ZInQ.Bridge.headline_of_casselsTateSquare
    (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.Headline
theorem ZInQ.Bridge.headline_of_casselsIV
    (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic) : ZInQ.Headline

-- Intermediate implications used in the proof of headline
theorem ZInQ.Bridge.headline_of_vanishing (hV : ZInQ.Bridge.VanishingAtOneCurves) : ZInQ.Headline
theorem ZInQ.Bridge.headline_of_rootNumber (hW : ZInQ.Bridge.RootNumberNegOneCurves) : ZInQ.Headline

-- Pole completeness, the manuscript's Theorem 5.2, from the Cassels–Tate input
theorem ZInQ.Bridge.poleCompleteness_of_casselsTateSquare
    (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.PoleCompleteness

-- the kernel's hypothesis `hRC`, the manuscript's Theorem 5.3 (the restricted converse)
theorem ZInQ.Bridge.restrictedConverseGenuine :
    ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine

-- the six-contact height bound with a constant that exists but is not computed, in the kernel's two forms
theorem ZInQ.Bridge.logContactMin : ZInQ.LogContactMin
theorem ZInQ.Bridge.sixContactMinExists : ZInQ.SixContactMinExists
```

## Scope and assumptions

The proof takes the height bound `sixContactMinExists` from the abc theorem in openai/math. For pole completeness
it proves that the functional equation of E_ℓ has sign −1 for every positive squarefree ℓ ≡ 11 (mod 12), where
E_ℓ is the curve y² = x(x − ℓ)(x + 3ℓ). This forces L(E_ℓ, 1) = 0. The rank theorem in openai/math then supplies a
rational point of infinite order. The kernel's descent and simultaneous construction give pole completeness, so
`ZInQ.headline_of_sixContactMinExists_poleCompleteness` applies. See [Determining the sign](#determining-the-sign)
for the calculation.

The conditional theorems `headline_of_casselsIV` and `headline_of_casselsTateSquare` give a separate proof from
the input of Lemma 5.4 and finiteness of the Tate–Shafarevich group. The Cassels–Tate pairing remains
unformalized here. The proof of `headline` avoids that input. The package also proves the manuscript's Theorem
5.3 using finiteness of Tate–Shafarevich groups and the rank part of the Birch and Swinnerton-Dyer conjecture.

`ZInQ.Headline` quantifies over the number of witnesses and the polynomial. Its statement was frozen on
2026-12-13 ([docs/DECISIONS.md](../docs/DECISIONS.md)). It imposes no bounds on the number of variables, degree or
coefficients. The proof chooses a sufficiently large height constant whose value it does not compute.

The separate Lean 4.35.0 kernel does not import this package. Its bounded target `ZInQ.OneProof.frozenTarget`
still takes 25 hypotheses, the 20 behind the height estimate H together with `hRC`, `hCT`, `es24`,
`gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`. The kernel's [open statements](../docs/one-proof/OPEN.md)
and counts are unchanged. Lean cannot load modules compiled with a different version, so the bridge builds
copies of the required kernel sources with openai/math's Lean 4.34.1 and Mathlib revision.

## The headline

### The alternative proof from Cassels–Tate

This subsection and the next describe `headline_of_casselsTateSquare` and `headline_of_casselsIV`. Both
use two results from openai/math at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.

- `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, the abc conjecture, through `ZInQ.Bridge.sixContactMinExists`
  (see "The height bound" below);
- `OAI.NumberTheory.ShaFiniteness.main`, the finiteness of Tate–Shafarevich groups, through `ZInQ.Bridge.finite_sha`
  (see "Theorem 5.3" below).

The recorded audit of `headline_of_casselsTateSquare` traversed 248,639 constants in types, definitions and
proofs. Neither `OAI.NumberTheory.BSD.RADCOM.main` nor Theorem 5.3 occurred in that proof.

From the kernel, compiled here from its own text (see "How the statements are shared with the kernel"):

- `ZInQ.headline_of_sixContactMinExists_poleCompleteness`. The kernel's main theorem needs the height estimate with
  the fixed constant H₆(D), because the guard of its multiplication relation and the bound of its precision relation
  are built from that constant. In `ZInQKernel/Qualitative/` the guard (48m)¹³ and the shift mκ of the precision
  relation are chosen after a natural number m above the height constant, so any constant will do. Those four files
  are ported from [nasqret/z-in-q-lean](https://github.com/nasqret/z-in-q-lean)
  (`ThirdParty/ZInQLeanQualitative/NOTICE.md`). As in the main theorem, the slope representation comes from route AP,
  that is, from the kernel's proof of Szemerédi's theorem in the primes (`ZInQ.greenTaoDense`), which rests on the
  vendored Lean proof of the Green–Tao theorem (`ThirdParty/GreenTao/`).
- For pole completeness: Lemma 5.4 from its input (`PoleS12.lemma54At_of_casselsTate`), the complete 2-descent on the
  curves E_ℓ (`PoleRC.descentGlueM`), Mordell's theorem for them (`PoleRC.mordellWeilM`), the simultaneous construction
  (`PoleS12.simultaneousConstruction`), and Theorem 5.2 from these (`PoleRC.poleCompleteness_of_crm`). The kernel proves
  all five.

From this package: the first three steps of the proof of Theorem 5.3 below, which turn corank one into rank one
(`finite_sha`, `fg_point_rat`, `rank_eq_one_of_selmerCorankOne`). The second of them rests on Tau Ceti's Mordell–Weil
theorem over number fields, as described there.

### Steps in the conditional proof

E_ℓ is the curve y² = x(x − ℓ)(x + 3ℓ), for a positive squarefree ℓ ≡ 11 (mod 12). The kernel writes the 2-Selmer
group of E_ℓ as an explicit system `SelM ℓ` of pairs of integers, and "dimension three" means that it has 8 elements.

| Step | Lean | File |
| --- | --- | --- |
| If the 2-Selmer system of E_ℓ has dimension three, the ℤ₂-corank of Sel_{2^∞}(E_ℓ/ℚ) is 1. This is the kernel's Lemma 5.4, and the one place where the hypothesis is used. | `PoleS12.lemma54At_of_casselsTate` | the kernel's `Contrib/OneProof/Lemma54FromCasselsTate.lean` |
| Then E_ℓ(ℚ) has rank 1, because the Tate–Shafarevich group of E_ℓ is finite, so E_ℓ has a rational point of infinite order. | `exists_not_isOfFinAddOrder_of_casselsTateSquare` | `ZInQBridge/PoleCompleteness.lean` |
| Then every class (β, 1) of the 2-Selmer system is the class of a rational point (the kernel's statement CR_M), by the kernel's 2-descent and Mordell's theorem for E_ℓ. | `crm_of_casselsTateSquare` | `ZInQBridge/PoleCompleteness.lean` |
| Pole completeness, from CR_M and the kernel's simultaneous construction. | `poleCompleteness_of_casselsTateSquare`, `poleCompleteness_of_casselsIV` | `ZInQBridge/PoleCompleteness.lean` |
| The headline, from the height bound of this package and pole completeness. | `headline_of_casselsTateSquare`, `headline_of_casselsIV` | `ZInQBridge/Headline.lean` |

The manuscript and `frozenTarget` reach the point of infinite order another way. Theorem 5.3 turns corank one into
analytic rank one, and three printed theorems (Ligozat's newform for Cremona's curve 24A1, Gross–Zagier's Theorem
(7.3) and Atkin–Li's theorem on twists of newforms) turn analytic rank one into a point. An `example` in
`ZInQBridge/PoleCompleteness.lean` checks that the first half of that route also gives CR_M from what this package
proves (`PoleRC.crm_of_restrictedConverse_proved_pt` with `restrictedConverseGenuine`). The theorems above do not go
through it.

### From a zero of L(E_ℓ, s) at s = 1

`ZInQBridge/RootNumber.lean` gets the same point of infinite order from the L-function. It states three
propositions that the kernel does not have:

```lean
-- L(E, 1) = 0, in the convention of the kernel's `AnalyticRankOne`
def ZInQ.Bridge.VanishesAtOne (E : WeierstrassCurve ℚ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧ F 1 = 0

-- L(E_ℓ, 1) = 0 at the curves of Lemma 5.4
def ZInQ.Bridge.VanishingAtOneCurves : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 → (PoleRC.SelM ℓ).ncard = 8 → VanishesAtOne (curve ℓ)

-- the functional equation of L(E_ℓ, s) has sign −1
def ZInQ.Bridge.RootNumberNegOneCurves : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 →
    ∃ L Λ : ℂ → ℂ, RankCircuits.HW.IsCompletion (curve (ℓ : ℚ)) L Λ ∧ ∀ s : ℂ, Λ (2 - s) = -Λ s
```

`VanishesAtOne` needs only Mathlib's `E.LSeries`. `OAI.NumberTheory.RankCircuits.HW.IsCompletion E L Λ` is OpenAI's
definition of a completed L-function: L is the entire continuation of the Euler product of E, Λ is entire,
Λ(s) = N^(s/2) (2π)^(−s) Γ(s) L(s) for Re s > 0 and some positive integer N, and Λ(2 − s) = w Λ(s) for every s, with
w = 1 or w = −1.

| Step | Lean |
| --- | --- |
| A zero at s = 1 gives a rational point of infinite order. An entire function that agrees with `E.LSeries` for Re s > 3/2 is OpenAI's L-function of E, and OpenAI's theorem makes m points that are independent modulo torsion from a zero of order at least m. | `isLFunction_of_eq_lSeries`, `exists_not_isOfFinAddOrder_of_vanishesAtOne`, from `OAI.NumberTheory.BSD.RADCOM.independent` |
| CR_M, pole completeness and the headline from `VanishingAtOneCurves`, by the kernel's 2-descent, Mordell's theorem for E_ℓ and the simultaneous construction, as in the table above. | `crm_of_vanishing`, `poleCompleteness_of_vanishing`, `headline_of_vanishing` |
| The input of Lemma 5.4 gives `VanishingAtOneCurves`: Lemma 5.4 gives corank one where the 2-Selmer system has 8 elements, and Theorem 5.3, which this package proves, turns corank one into analytic rank one. | `vanishingAtOneCurves_of_casselsTateSquare` |
| Sign −1 gives a zero at s = 1, at every E_ℓ: Λ(1) = −Λ(1), and Λ and L have the same zeros for Re s > 0. | `vanishesAtOne_of_sign`, `vanishingAtOneCurves_of_rootNumber`, `headline_of_rootNumber` |

An `example` in the file shows how the Cassels–Tate input also yields the headline through
`headline_of_vanishing`. The two proofs use different theorems from openai/math.
`headline_of_vanishing` uses the abc conjecture, OpenAI's theorem on the rank (`RADCOM.independent` for the point, `RADCOM.main` for the existence of the L-function) and OpenAI's
modularity theorem (`OAI.NumberTheory.RankCircuits.LT.modularity`, through `lSeries_eq`, which identifies OpenAI's
L-function with Mathlib's L-series). The earlier audit of `headline_of_vanishing` traversed 496,130 constants.
These excluded `OAI.NumberTheory.ShaFiniteness.main`, `ZInQ.Bridge.finite_sha` and
`ZInQ.Bridge.restrictedConverseGenuine`.

### Determining the sign

The proof in [`ZInQBridge/RootNumber/`](ZInQBridge/RootNumber/) fixes a single modular form f for
E₋₁, the curve y² = x(x + 1)(x − 3). Write N for its level and let w be the sign in the convention
`f | W_N = −w f`. For each positive squarefree ℓ ≡ 11 (mod 12), let χ denote the Jacobi character modulo ℓ.
The key is that the same w and N occur for every ℓ. Two rank-one curves determine all the sign information
needed from them.

| Step | Lean declarations | Source files |
| --- | --- | --- |
| Modularity supplies the form for E₋₁. Good reduction away from 2 and 3 implies N = 2ᵃ · 3ᵇ. Hence ℓ is coprime to N. | `LT.modularity`, `atlas_neg_one`, `level_eq` | [TwistAtlas.lean](ZInQBridge/RootNumber/TwistAtlas.lean), [Sign.lean](ZInQBridge/RootNumber/Sign.lean) |
| For each prime q not dividing 6ℓ, substitute x = −ℓu in the point count over 𝔽_q. Quadratic reciprocity identifies the trace multiplier (−ℓ/q) with χ(q). | `lp_curve`, `legendreSym_neg_eq_jacobiSym`, `lp_curve_eq_twist` | [PointCount.lean](ZInQBridge/RootNumber/PointCount.lean), [QuadChar.lean](ZInQBridge/RootNumber/QuadChar.lean), [TwistAtlas.lean](ZInQBridge/RootNumber/TwistAtlas.lean) |
| Primitivity gives a nonzero Gauss sum. Dividing the χ-weighted sum of translations of f by this sum gives coefficients χ(n)aₙ. The slash action gives level Nℓ² and the Fricke eigenvalue −wχ(−N). The Mellin transform then gives functional equation sign wχ(−N). | `gaussSum_jacobiChar_ne_zero`, `score_twistSum`, `invAt_twistSum`, `fricke_twistSum`, `exists_twist_completion` | [QuadChar.lean](ZInQBridge/RootNumber/QuadChar.lean), [TwistFE.lean](ZInQBridge/RootNumber/TwistFE.lean) |
| Remove the finitely many exceptional Euler factors. The remaining products agree on Re s > 3/2, and the identity theorem extends the resulting equality. The removed factors are nonzero at 1 and the completed function is nonzero at 2. Comparing the functional equations near 1 forces their signs to agree, even when both functions vanish at 1. | `atlas_poly_eval_ne`, `sign_eq_of_eulerFactors_eq`, `completion_two_ne_zero`, `sign_curve_eq` | [TwistAtlas.lean](ZInQBridge/RootNumber/TwistAtlas.lean), [Rigidity.lean](ZInQBridge/RootNumber/Rigidity.lean), [Sign.lean](ZInQBridge/RootNumber/Sign.lean) |
| Since χ(−1) = −1 and χ(3) = 1, the sign of E_ℓ is −wχ(2)ᵃ. | `jacobiSym_neg_two_pow_mul_three_pow`, `sign_curve_eq` | [QuadChar.lean](ZInQBridge/RootNumber/QuadChar.lean), [Sign.lean](ZInQBridge/RootNumber/Sign.lean) |
| For ℓ = 959 and 1139, explicit points give at least five distinct descent classes. The kernel's count gives at most eight. With four rational points killed by 2, these bounds force rank one. The rank theorem gives a simple central zero, which forces sign −1. | `PoleS12.dimThreeCount`, `rank_curve_959`, `rank_curve_1139`, `functionalEquation_neg_of_rank_one` | [Calibration.lean](ZInQBridge/RootNumber/Calibration.lean), [RankOne.lean](ZInQBridge/RootNumber/RankOne.lean) |
| At 959, χ(2) = 1 forces w = 1. At 1139, χ(2) = −1 forces (−1)ᵃ = 1. Thus −wχ(2)ᵃ = −1 for every allowed ℓ. The central zero argument now gives the headline. | `rootNumberNegOneCurves`, `headline_of_rootNumber`, `headline` | [Sign.lean](ZInQBridge/RootNumber/Sign.lean), [RootNumber.lean](ZInQBridge/RootNumber.lean) |

Here are the points used in [Calibration.lean](ZInQBridge/RootNumber/Calibration.lean). In both rows
x + 3ℓ is β times a rational square and x − ℓ is a rational square. This gives the descent class (β, 1).

| ℓ | χ(2) | β | (x, y) |
| --- | --- | --- | --- |
| 959 = 7 · 137 | 1 | 137 | (230297/64, 126972285/512) |
| 1139 = 17 · 67 | −1 | 17 | (26265833/5776, 154232316315/438976) |

The final application is `headline_of_rootNumber rootNumberNegOneCurves`. The two calibrating curves use the
kernel's finite 2-Selmer calculation. The proof of the sign for general ℓ requires no condition on the size of
`SelM ℓ` and no computation of the exact conductor of E₋₁.

## Theorem 5.3

### What it uses

From openai/math at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (its scope document is
[lean/docs/386.md](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md)):

- `OAI.NumberTheory.ShaFiniteness.main`: the Tate–Shafarevich group of every elliptic curve over ℚ is finite;
- `OAI.NumberTheory.BSD.RADCOM.main`: for every elliptic curve E over ℚ, exactly one entire function L agrees with the
  Euler product of E for Re s > 3/2, and the order of vanishing of L at s = 1 is the rank of E(ℚ).

From Tau Ceti: the Mordell–Weil theorem over number fields (`WeierstrassCurve.Affine.fg_point_of_numberField`). The
kernel's copy of Tau Ceti does not have it yet, so its six files are copied into `ZInQBridge/TauCetiMW/` from the Tau
Ceti commit that openai/math pins (`3bed7e37f3c504a99e8c07e9f309540812a7aa90`), with their imports pointed at the
kernel's copy.

### The proof

Theorem 5.3 says: for every positive squarefree ℓ ≡ 11 (mod 12), if the ℤ₂-corank of Sel_{2^∞}(E_ℓ/ℚ) is 1, then
L(E_ℓ, s) vanishes to order exactly 1 at s = 1, where E_ℓ is the curve y² = x(x − ℓ)(x + 3ℓ). The proof has four steps,
and each holds for every elliptic curve E over ℚ.

| Step | Lean | Files |
| --- | --- | --- |
| The kernel's Tate–Shafarevich group `sha E` maps injectively into OpenAI's `Sha E`, so it is finite. The two are defined differently: the kernel's is cut out of Tau Ceti's continuous cohomology of the absolute Galois group with coefficients in E(ℚˢ), OpenAI's out of crossed homomorphisms into E(Q̄); both impose vanishing over ℝ and over every ℚ_p. | `finite_sha` | `ZInQBridge/ShaCompare.lean`, `ShaCompare/` |
| E(ℚ) is finitely generated. | `fg_point_rat` | `ZInQBridge/MordellWeil.lean`, `TauCetiMW/` |
| If the corank is 1, then E(ℚ) has rank 1. For every n, the group Sel_{2^n} has between \|E(ℚ)/2^n\| and \|E(ℚ)/2^n\|·\|Sha\| elements, and between \|Sel_{2^∞}[2^n]\| and \|E(ℚ)[2^∞]\|·\|Sel_{2^∞}[2^n]\| elements; comparing the growth in n gives the rank. | `rank_eq_one_of_selmerCorankOne` | `ZInQBridge/Counting.lean`, `SelmerCount/`, `RestrictedConverseOfSha.lean` |
| If E(ℚ) has rank 1, then L vanishes to order 1 at s = 1, in the kernel's sense (`ZInQ.Manuscript.AnalyticRankOne`, stated with Mathlib's `E.LSeries`). | `analyticRankOne_of_rank_eq_one` | `ZInQBridge/AnalyticRank.lean` |

`ZInQBridge/RestrictedConverse.lean` puts them together.

The headline theorems use the first three steps and not the fourth: they need the rank, not the L-function.

## The height bound

### What it uses

From openai/math at the same commit (scope document
[lean/docs/383.md](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/383.md)):
`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, the abc conjecture in the form: for every ε > 0 there is K such
that c < K · rad(abc)^(1+ε) for all positive integers a, b, c that are pairwise coprime and satisfy a + b = c.

From the kernel: the ten files of `ZInQKernel/Contrib/OneProof/BhargavaBurungale/`, which pull request #576 adds. That
pull request was a draft on 2026-12-20, and the branch that added the height bound to this package merged it (at
`9e815537`). The files state classical abc as `ZInQ.BhargavaBurungale.ClassicalABC` and derive from it, for every
finite set S of primes, a constant B with h(u) ≤ B + log M_S(u) for every rational u outside the contact set 𝒞 = {0,
−15, −20, −24, −30, −60} (`rationalLogHeightInput_of_classicalABC`). For u = a/b in lowest terms they apply abc to the
identity Δ³ = 243 f² + 100 k², where f = a(a + 20b)(a + 30b), k = (a + 15b)(a + 24b)(a + 60b) and Δ = (2a + 30b)² +
3(a + 30b)². Here h(u) = log max(|a|, b), and M_S(u) is the product of the primes outside S at which u − c has
positive odd valuation for some c in 𝒞.

### The proof

| Step | Lean | File |
| --- | --- | --- |
| Classical abc as the kernel states it. OpenAI's radical and the kernel's are the same function, by `rfl`. The kernel asks only that a and b be coprime, which with a + b = c makes the three pairwise coprime; it asks for c ≤ K · rad(abc)^(1+ε) with K > 0, and OpenAI's strict bound with K gives that with max(K, 1). | `classicalABC` | `ZInQBridge/ClassicalABC.lean` |
| Every element of the kernel's set `Mult.S_mul` is prime. The kernel proves this in a module that would bring 62 more modules into the bridge, so it is proved again here, from four lemmas of modules the bridge does import. | `prime_of_mem_S_mul` | `ZInQBridge/Height.lean` |
| The kernel's derivation at S = `Mult.S_mul` gives B with h(u) ≤ B + log M(u). Since M(u) ≥ 1, the constant C = max(B, 1) gives h(u) ≤ C · (1 + log M(u)). | `logContactMin` | `ZInQBridge/Height.lean` |
| The kernel's `sixContactMinExists_of_logContactMin`. | `sixContactMinExists` | `ZInQBridge/Height.lean` |

The second and third steps use nothing about `Mult.S_mul` except that it is a finite set of primes. What the kernel's
derivation lacks on Lean 4.35.0 is therefore one statement, `ClassicalABC`, which is about natural numbers and real
powers only.

This is not the kernel's hypothesis H. H is `ZInQ.SixContactMin`, the bound h(u) ≤ H₆(D) · M(u)²⁴ with the fixed
constant H₆(D), and abc gives a constant that exists and that nothing here bounds. `LogContactMin` and
`SixContactMinExists` (`ZInQKernel/Hypotheses/HeightExists.lean`) are the bounds with the constant quantified. The
route chosen on 2026-12-13 ([docs/DECISIONS.md](../docs/DECISIONS.md)) is to reach `ZInQ.Headline` with such a bound
in place of H, and `ZInQ.headline_of_sixContactMinExists_poleCompleteness` is that step. The 20 open statements of H
are as they were.

## How the statements are shared with the kernel

The bridge uses the kernel's own `ZInQ.Headline` and its proof from the two intermediate results.
`ZInQBridge/RootNumber.lean` defines `VanishesAtOne`, `VanishingAtOneCurves` and `RootNumberNegOneCurves`
using Mathlib, the definitions in openai/math and the kernel's `curve` and `SelM`. The modules under
`ZInQBridge/RootNumber/` add the integral model, Jacobi character, twisted Euler data and twist of a cusp form
used to prove the last proposition. The implication `vanishingAtOneCurves_of_rootNumber` supplies the second.

`sync_kernel.py` copies every module that the bridge imports from the kernel's checkout into `kernel-src/`.
Lake compiles all 1,338 copies with Lean 4.34.1.

- 1,076 modules of `ZInQKernel/`: 530 of Tau Ceti (`Contrib/TauCeti/`), 56 of `Contrib/OneProof/` and
  `Contrib/PoleRC/`, and 490 of the kernel proper, with `Main.lean`, `MainGreenTao.lean`, `MainQualitative.lean`
  and `Target.lean` among them;
- 31 modules of the upstream helper snapshot `lean/ZInQ/`;
- 231 modules of the vendored Lean proof of the Green–Tao theorem, `ThirdParty/GreenTao/`.

Theorem 5.3 imports 415 of them, the height bound 29 and pole completeness 609; the headline imports all of them.

65 of the 1,338 do not compile on the older Mathlib as they stand, and `kernel-4.34.1.patch` adapts them: 56 of Tau
Ceti and 9 of the kernel proper. The modules of the snapshot and of the Green–Tao proof compile unchanged. The 84
hunks of the patch change proofs, names of Mathlib lemmas in proofs, and imports. Five of the proofs are not the
proof of a theorem: three prove a proposition inside a definition (`MulEquiv.resFunctorEquiv`,
`comapMk'OpenNormalOrderIso` and the private `fixingSubgroupMulEquiv`), and two are written as an argument inside
the statement of a theorem (`Subgroup.congrOfMapEq_trans`, `kummerCharacter_algebraMap_mul`). The patch also changes
eight other things:

- the body of the definition `quotientAlgEquivResidueFieldOfPrime` (the same equivalence, packaged differently), an
  instance argument of three theorems of `RingTheory/Valuation/Discrete/Order.lean`, and one added instance in
  `FieldTheory/FunctionField/Place/Basic.lean`, these three in the theory of valuations and places of function fields;
- `Preorder` strengthened to `PartialOrder` in two lemmas of `Order/CompactlyGenerated.lean`;
- the statement of the theorem `divisorGaloisAction_principal` (`…/FunctionField/Galois/Divisor.lean`), in which
  `MonoidHomClass.toMonoidHom` stands for `MonoidHom.ofClass`, the name the kernel's Mathlib gives the same function;
- one added lemma in `GroupTheory/Index/Exact.lean`, `Subgroup.card_ker_mul_card_range`, with its additive form,
  which the older Mathlib does not have;
- a higher `maxHeartbeats` for one private theorem of `…/ContCohomology/Additive.lean`;
- one added import at the top of `ZInQKernel/Model/Field/Basic.lean`, of `ZInQBridge/MathlibPort/QuadraticAlgebraInt`.

That last file is the bridge's, not the kernel's. The last section of `Model/Field/Basic.lean`, on the order ℤ[√2],
uses `Mathlib/Algebra/QuadraticAlgebra/Int.lean` and declarations beside it that the older Mathlib does not have, and
the main proof uses that section. So the file copies those declarations from Mathlib v4.35.0, under Mathlib's names;
its header says which, and what was changed.

None of this reaches the statements. `StatementDeps.lean` walks the dependencies of each statement in the compiled
environment, through the type of every constant and the body of every definition, and `statement_report.py` compares
what it finds with the patch:

```
lake env lean StatementDeps.lean    # writes statement-deps.tsv
python3 statement_report.py
```

| Statement | Constants it depends on | Declarations that hold them | Kernel declarations (modules) | Of these, on a line the patch changes |
| --- | --- | --- | --- | --- |
| `RestrictedConverseGenuine` | 7,696 | 4,807 | 59 (13) | 0 |
| `LogContactMin` | 2,836 | 2,101 | 36 (10) | 0 |
| `SixContactMinExists` | 2,836 | 2,101 | 36 (10) | 0 |
| `BhargavaBurungale.ClassicalABC` | 1,844 | 1,437 | 2 (1) | 0 |
| `Headline` | 862 | 740 | 1 (1) | 0 |
| `PoleCompleteness` | 628 | 530 | 4 (1) | 0 |
| `PoleS12.CasselsTateSquareCurves` | 4,666 | 3,187 | 48 (14) | 0 |
| `SelmerTwoPower.CasselsIVThm11Elliptic` | 4,268 | 2,944 | 46 (13) | 0 |
| `Bridge.VanishingAtOneCurves` | 6,349 | 4,090 | 3 (2) | 0 |
| `Bridge.RootNumberNegOneCurves` | 6,504 | 4,346 | 1 (1) | 0 |

The last six rows are the conclusion of the headline theorems, the statement of Theorem 5.2, the two forms of the
input of Lemma 5.4, and the two families of analytic statements defined by the bridge. Under those two the kernel's
declarations are `Manuscript.curve`, and for the first also `PoleRC.SelM` and `PoleRC.LocM`. A few constants in a
row (6, 4, 4, 1, 0, 0, 2, 1, 6 and 14) are compiler-made helpers without a source position of their own; none of
them is the kernel's. One kernel module under any of the statements is adapted,
`…/ContCohomology/ExplicitFunctoriality.lean`, which is under Theorem 5.3 and under both forms of the input of
Lemma 5.4:
the patch changes its line 1002, inside a proof, and the four definitions the statements use are declared at lines
68–76, 239–244, 357–362 and 738–743. So every kernel declaration that a statement depends on is compiled from text
the patch leaves alone. `statement_report.py` fails if that stops being true.

This is a check of the statements, not of the proofs. The proof of the headline runs through the 65 adapted modules
too, and what stands behind it there is that Lean 4.34.1 compiled them, with the changes listed above.

The other declarations are Mathlib's and Lean's own, and there the two builds differ: the bridge has Lean 4.34.1 and
Mathlib `d13f23b7`, the kernel Lean 4.35.0 and Mathlib `56a00585`. Given the source trees of the kernel's versions,
`statement_report.py --mathlib … --lean-src …` compares the text of each declaration:

| Statement | Mathlib: same text (of these, in another file) | Mathlib: differ | Lean: same text | Lean: differ | Batteries: not compared |
| --- | --- | --- | --- | --- | --- |
| `RestrictedConverseGenuine` | 3,937 (60) | 79 | 702 | 21 | 9 |
| `LogContactMin`, `SixContactMinExists` | 1,322 (38) | 16 | 700 | 20 | 7 |
| `BhargavaBurungale.ClassicalABC` | 907 (28) | 10 | 494 | 18 | 6 |
| `Headline` | 320 (8) | 1 | 405 | 13 | 0 |
| `PoleCompleteness` | 105 (4) | 1 | 404 | 16 | 0 |
| `PoleS12.CasselsTateSquareCurves` | 2,453 (55) | 48 | 615 | 17 | 6 |
| `SelmerTwoPower.CasselsIVThm11Elliptic` | 2,248 (55) | 42 | 586 | 16 | 6 |
| `Bridge.VanishingAtOneCurves` | 3,323 (59) | 68 | 664 | 21 | 9 |
| `Bridge.RootNumberNegOneCurves` | 3,592 (53) | 70 | 650 | 21 | 6 |

121 declarations differ in all, 103 of them under the eight statements of the kernel, and `--list FILE` writes them
to a file. Under Theorem 5.3 the 100 range from an added
attribute (`Complex.cos`) or a proof term written another way (`Multiset.Mem`) to definitions that changed: Lean
4.35.0 makes `Decidable` a structure where Lean 4.34.1 has an inductive type with two constructors; the kernel's
Mathlib calls `MonoidHom.ofClass` what the bridge's calls `MonoidHomClass.toMonoidHom`; `Valued` and the order on
subobjects (`PartialOrder.ofSetLike`) are set up differently. Of the 36 under the height bound, 33 are among those
100: `Decidable` and the definitions of Lean built on it (`dite`, `ite`, `Nat.decEq` and others), a comment inside
`Lean.SourceInfo`, additive definitions that the kernel's Mathlib generates with `to_additive` and the bridge's writes
out (`zsmulRec`, `SubNegMonoid.sub'`), a doc comment (`DistribLattice`), and proof terms written another way. The
other three are in `QuadraticAlgebra`, which reaches the statement through the field ℚ(√2) in the definition of the
constant c_* of `Mult.S_mul`: the kernel's Mathlib writes the cast of a rational q as `.C q` where the bridge's writes
`⟨q, 0⟩`, which is what `.C q` unfolds to (`instRatCast`, `instNNRatCast`), and one proof inside
`instAddCommGroupWithOne` differs. The headline, pole completeness and the two forms of the input of Lemma 5.4 add
none: the 65 declarations that differ under either form of that input are among the 100 under Theorem 5.3, and the
14 under the headline and 17 under pole
completeness are `Multiset.Mem`, `Decidable` with the definitions of Lean built on it, and `Lean.SourceInfo`. So each
statement is the same text in both builds, but the two builds do not unfold it to the same term.

For the two analytic statements defined in this package, the comparison measures how far
the Mathlib and Lean beneath them have moved. `VanishingAtOneCurves` adds no declaration: the 89 that differ under
it are among the 100 under Theorem 5.3. `RootNumberNegOneCurves` adds 18, under Mathlib's Γ-function and under ℤ_p:
the definitions of a measurable space and of the Borel σ-algebra, of the L^p seminorm, of `PadicInt`, and others. It
also rests on four definitions of openai/math (`HW.IsCompletion`, `HW.IsLFunction`, `HW.Euler`, `HW.localFactor`),
which the kernel's build does not have and the comparison leaves out, as it does the two declarations of this
package under each.

## Build it

The recorded Linux builds used [elan](https://github.com/leanprover/elan), git, Python 3 and a many-core server.
Allow about 60 GB of disk for a fresh build. The earlier bridge imported 16,068 modules of openai/math on top
of Mathlib. With 48 jobs on a 64-core server the earlier setup and build took 35 minutes, 27 of them in
`lake build`, and left 51 GB in `bridge/`. That was measured for Theorem 5.3 alone, with 15,742 modules of
openai/math and 415 copied kernel modules. The height bound added 326 modules of openai/math. Of those,
312 were compiled separately in one minute and the other 14 had been compiled with other openai/math proofs.
With OpenAI's modules already built, the 1,338 copied modules and the 23 then in the bridge compiled in 11
minutes with 48 jobs and took 5.6 GB. These measurements predate the sign calculation.

```
cd bridge
./setup.sh                                    # openai/math at the pinned commit, and kernel-src/
(cd openai-math/lean && lake update)          # OpenAI's own step: fetches its dependencies and applies its patches
(cd openai-math/lean && lake exe cache get)   # Mathlib's compiled files, if lake update did not fetch them
lake build                                    # OpenAI's modules that the bridge imports, then the bridge
lake env lean ProofCheck.lean                 # theorem types, axioms and proof dependencies
lake env lean StatementDeps.lean              # statement dependencies
python3 statement_report.py                  # compare those dependencies with the compatibility patch
```

`ProofCheck.lean` checks `headline` against both `ZInQ.Headline` and its expanded polynomial statement.
It checks the exact types of `headline` and `rootNumberNegOneCurves` and rejects any dependency of either
theorem on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. The 27
`#print axioms` commands cover both the final declarations and intermediate theorems. Each should report
only the three standard axioms.

The first two dependency traversals report on `headline_of_casselsTateSquare` and `headline_of_vanishing`.
Earlier runs found 248,639 and 496,130 constants respectively. The third traversal starts from `headline` and
checks that it uses the sign argument, both rank-one examples, the height bound and pole completeness from
vanishing. Among the dependencies it checks are `XL.Modularity.completion` for completed L-functions,
`EllipticRank.upper` for nonvanishing at 2, `RADCOM.main` and `RADCOM.independent` for the rank argument,
and `PoleS12.dimThreeCount` for the two descent calculations. It rejects dependencies on the two
Cassels–Tate assumptions and their conditional headline theorems. A successful audit of an earlier
conditional theorem alone does not certify the final theorem.

Three things to know:

- `setup.sh` leaves an existing `openai-math` as it is and checks only its commit, so `openai-math` can be a link to a
  checkout of openai/math that is already built.
- openai/math's lakefile runs git while Lake reads it: it clones eleven of its dependencies and applies the patches in
  its `patches/` folder to them, and to sixteen more after `lake update`. It refuses dependencies that are not in
  `.lake/packages` under its own folder, which is why this package's `lakefile.toml` sets `packagesDir` to that folder.
- `lake-manifest.json` was written by `lake update` in `bridge/`. It pins the 59 dependencies at the commits of
  openai/math's own manifest. Do not run `lake update` here again unless `openai-math.rev` changes.

## Verification history and scope

### Unconditional headline

On 2026-12-21 UTC, the check used a clean Linux clone of
[`1213f0d88`](https://github.com/Deicyde/diophantine-z-q/commit/1213f0d883ea3d3700c12799a0a684b2debe0817)
on top of main at `204723756`. The clone took the proof commit from a Git bundle. It started without a
bridge build directory. The pinned build of openai/math was linked through a private overlay mount.
The toolchain was Lean 4.34.1, with Mathlib `d13f23b7` and openai/math `25d68c07`.

- `python3 scripts/check_target.py` accepted both frozen statements. After `./setup.sh`, the generated copy
  of `ZInQKernel/Target.lean` matched the original byte for byte.
- `lake build` with 48 jobs finished in 8 minutes 16 seconds with exit code 0. Of 26,381 Lake jobs, fresh
  compilations covered all 1,338 copied modules and all 32 bridge modules, including the eight new modules
  and the root. No openai/math module was recompiled. The log contains warnings, including the local
  changes in 27 patched dependencies, and no errors or mentions of `sorry`.
- `lake env lean ProofCheck.lean` accepted the exact types and the expanded polynomial statement. Each of
  the 27 axiom lists was `[propext, Classical.choice, Quot.sound]`. The dependency walks visited 248,639
  constants for `headline_of_casselsTateSquare`, 496,130 for `headline_of_vanishing` and 496,680 for
  `headline`. The last walk found both rank calculations, the twist and sign comparison, the abc theorem,
  the rank and modularity theorems, `EllipticRank.upper`, `PoleS12.dimThreeCount` and `greenTaoDense`.
  It found neither Cassels–Tate assumption, neither of the two conditional headlines using them, nor
  `ShaFiniteness.main`, `finite_sha` or `restrictedConverseGenuine`.
- `lake env lean StatementDeps.lean` and `python3 statement_report.py` passed. All ten rows matched
  [the statement table](#how-the-statements-are-shared-with-the-kernel) from main. No kernel declaration
  under those statements met a line changed by the patch. This run did not repeat the optional comparison
  with the sources of the kernel's versions of Mathlib and Lean. No tracked file changed during the build
  or the checks.

### Earlier builds

These checks began on a 64-core Linux server on 2026-12-20.

For Theorem 5.3, before the height bound was added, with the kernel sources of main at `498e451f0`:

- The five commands above in an empty folder, with 48 jobs. The Lean toolchain and Mathlib's downloaded cache files
  were on the machine already. `setup.sh` cloned openai/math at the pinned commit, and `lake update` left its 59
  dependencies, 27 of them patched, in the same state as in the build described next. `lake build` finished with exit
  code 0 and no error after compiling 15,742 modules of openai/math, the 415 kernel modules and the 18 modules of the
  bridge (25,118 jobs with Mathlib and the other dependencies), and `lake-manifest.json` was unchanged afterwards.
  That run began with an earlier draft of two files of this folder: `sync_kernel.py`, whose `kernel-src/` was the same
  file for file, and `ZInQBridge/TauCetiMW/…/BadPrimes.lean`, in which one comment line differed. With the files as
  committed then, `lake build` recompiled that one module and again finished with exit code 0.
- `lake build` with `openai-math` linked to a checkout of openai/math that `lake build` in `openai-math/lean` had built
  before: Lake found OpenAI's modules up to date, wrote no file into that checkout, and compiled only the kernel
  modules and the bridge.
- In both, `lake env lean ProofCheck.lean` printed `[propext, Classical.choice, Quot.sound]` for the theorem and for
  each of its four steps.

For both results, with the files of this folder as commit `e973b17c8` has them and the kernel sources of main at
`498e451f0` with pull request #576 (`9e815537`) merged:

- `lake build OAI.NumberTheory.ABC.Main` in `openai-math/lean` of the linked checkout, with 48 jobs: exit code 0 after
  compiling the 312 modules that OpenAI's abc theorem needs and the earlier builds had not compiled.
- `./setup.sh` and `lake build` in an empty folder with `openai-math` linked to that checkout, with 16 jobs: exit code
  0 and no error in six minutes, after compiling the 444 copied modules and the 20 modules of the bridge (25,475 jobs
  with OpenAI's modules, Mathlib and the other dependencies, all found up to date). No file was written into the
  checkout, and `lake-manifest.json` was unchanged.
- `lake env lean ProofCheck.lean` accepted the four `example`s and printed `[propext, Classical.choice, Quot.sound]`
  on each of its eight lines. No `sorry`, and no axiom beyond Lean's three standard ones, in OpenAI's three theorems
  or in anything between them and the kernel's statements.
- `StatementDeps.lean` and `statement_report.py`, with the results given above.
- After these, a comment in `ZInQBridge/Height.lean` was reworded. `lake build` recompiled that module and the root
  module and finished with exit code 0, and `ProofCheck.lean` printed the same eight lines.
- A second run on the same day, by another AI session than the one that wrote the bridge, from a clone of the pushed
  commit `cb58a85ee` in an empty folder on the same server, with `openai-math` linked to the same checkout and 16
  jobs. `./setup.sh` and `lake build` finished with exit code 0 and no error in four minutes, after compiling the same
  464 modules and none of OpenAI's, and no tracked file had changed afterwards. `ProofCheck.lean` printed the same
  eight lines, and `statement_report.py` printed the same report and the same list of 103 declarations. That session
  also checked, with a file that is not in the package, that the type of each of the four theorems is the kernel's
  statement itself (the type of `ZInQ.Bridge.logContactMin` is the constant `ZInQ.LogContactMin`, which
  `ZInQKernel.Hypotheses.HeightExists` declares), and that `kernel-src/` holds the kernel's files byte for byte for the
  ten kernel modules under the two height statements and for the one under `ClassicalABC`.

For the headline, with the files of this folder as commit `ded0051d8` has them and the kernel sources of that commit
(main at `498e451f0`, pull request #576, and the kernel's new files of commit `094e93494`):

- All 19,052 files of `bridge/`, `ZInQKernel/`, `lean/` and `ThirdParty/GreenTao/` in a new folder on the server were
  compared with the commit by blob hash and were identical. Then `./setup.sh` and `lake build` there with 48 jobs,
  with `openai-math` linked to the checkout built before: exit code 0 and no error in 11 minutes, after compiling the
  1,338 copied modules and the 23 modules of the bridge (26,372 jobs with OpenAI's modules, Mathlib and the other
  dependencies, all found up to date). No file was written into the checkout, and `lake-manifest.json` was
  unchanged.
- `lake env lean ProofCheck.lean` there accepted its `example`s and printed `[propext, Classical.choice, Quot.sound]`
  on each of its 13 lines of axioms. So there is no `sorry`, and no axiom beyond Lean's three standard ones, in the
  headline theorems or in anything they use: OpenAI's two theorems, the kernel's proof and the vendored proof of the
  Green–Tao theorem. Its last lines said that the proof of `headline_of_casselsTateSquare` depends on 248,639
  constants, among them `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, `OAI.NumberTheory.ShaFiniteness.main`
  and `ZInQ.greenTaoDense`, and not `OAI.NumberTheory.BSD.RADCOM.main` or `ZInQ.Bridge.restrictedConverseGenuine`.
- `StatementDeps.lean` and `statement_report.py` there, with the results given above.
- The kernel's side on Lean 4.35.0, in the kernel's own package with the same files (19,021 compared by blob hash),
  with 16 jobs: `lake build`, whose default target is the root module `ZInQKernel`, and `lake build` of the ten
  modules of the derivation from classical abc both finished with exit code 0, no error and no `sorry` warning.
  `#print axioms` gave the three standard axioms for `ZInQ.headline_of_sixContactMinExists_poleCompleteness`,
  `ZInQ.headline_of_logContactMin_poleCompleteness` and `ZInQ.Mult.slopeRepresentationAP`.
- Before that commit, pole completeness was proved through Theorem 5.3
  (`PoleRC.crm_of_restrictedConverse_proved_pt`), and the package compiled that way too. That proof remains as an
  `example` in `ZInQBridge/PoleCompleteness.lean`.

For `headline_of_vanishing` and `headline_of_rootNumber`, on 2026-12-21, with the files of commit `7492a092e`
(main at `f0d2f4af7` and `ZInQBridge/RootNumber.lean` with the changes it brings to this folder, `STATUS.md` and
`docs/DECISIONS.md`):

- A clone of the pushed commit from GitHub into an empty folder on the server, with `openai-math` linked to the
  checkout built before, read through a private overlay mount so that nothing was written into it. `./setup.sh` and
  `lake build` with 48 jobs: exit code 0, no error and no line that mentions `sorry`, in 8 minutes, after compiling
  the 1,338 copied modules and the 24 modules of the bridge and none of OpenAI's (26,373 jobs). No tracked file had
  changed afterwards, and `lake-manifest.json` was unchanged.
- `lake env lean ProofCheck.lean` accepted its `example`s and printed `[propext, Classical.choice, Quot.sound]` on
  each of its 18 lines of axioms, and the dependency lines for the two conditional proofs described above.
- A file that is not in the package checked that the type of each of 15 theorems is the implication between the
  named statement constants, among them `headline_of_vanishing : VanishingAtOneCurves → ZInQ.Headline`,
  `headline_of_rootNumber : RootNumberNegOneCurves → ZInQ.Headline` and
  `vanishingAtOneCurves_of_casselsTateSquare : PoleS12.CasselsTateSquareCurves → VanishingAtOneCurves`.
- `StatementDeps.lean` and `statement_report.py`, with and without the comparison against the kernel's Mathlib and
  Lean sources, with the results given above. The kernel modules under the two new statements (`PoleManuscript` and
  `PoleRC/Defs`) are compiled from copies byte-identical to the repository's files.

### Scope of the checks

- The kernel on Lean 4.35.0 never sees these proofs. Folding them into it needs either openai/math on the kernel's
  Lean version or the kernel on Lean 4.34.1.
- The package leaves Cassels's Theorem 1.1 of 1962 (`hCT`) and the Cassels–Tate pairing open. The proof of
  `ZInQ.Bridge.headline` uses the sign calculation in their place. It only needs the factorization N = 2ᵃ · 3ᵇ
  and the parity of a. It does not establish that the exact conductor is 48.
- `ZInQ.FrozenTarget` is not reached. `ZInQ.SixContactMin`, hypothesis H with its fixed constant, is not proved, and
  the headline gives no explicit bounds on the polynomial. openai/math also proves abc with an explicit constant,
  `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`: c ≤ cutoff(δ) · rad(abc)^(1+δ), where cutoff(δ) = 3^T and T =
  `heightThreshold (eta δ)`. The kernel's derivation does not give H with the constant H₆(D) from it: run with
  cutoff(1/11), the derivation gives h(u) ≤ B + log M(u) with a constant B larger than T, and where M(u) = 1, as at
  u = 1, hypothesis H asks for h(u) ≤ H₆(D). From the two sets of definitions, T is at least 2^(2^(3·2^6400050)) for
  every δ > 0, and H₆(D) is less than 2^(2^(2^8971)); this was worked out by hand and is not checked in Lean. The
  explicit bound would give `SixContactMinExists` with a named constant in place of the quantified one; the bridge
  does not state that.
- The derivation of the height bounds from classical abc is the kernel's, from pull request #576, which was a draft
  on 2026-12-20. Its ten files compile on Lean 4.34.1 unchanged; nothing here reviews them, and without them in
  `ZInQKernel/` `setup.sh` stops.
- The comparison establishes that the shared statements have the same source text. It does not establish
  identity of the elaborated terms across the two versions of Lean and Mathlib, where 103 of the declarations
  beneath the kernel statements differ (see above).
- The earlier builds compiled the imported proofs from openai/math. Their record reports no human review of
  those machine-written proofs by this project.
- These builds did not run a second checker such as `lean4export`, Comparator or `con-leche`. OpenAI's own
  comparator challenge for abc (`ComparatorChallenges/ClassicalABC.lean`) was not run here either.
- The earlier builds compiled 15,742 of the 16,068 imported openai/math modules from `bridge/` and the rest
  in `openai-math/lean`. They then linked `openai-math` to that checkout. The subsequent checks, including the unconditional
  headline, reuse those dependencies.
- The four files of `ZInQKernel/Qualitative/` are a port of nasqret/z-in-q-lean's, made by an AI agent for this
  change. Lean checked the port; no person has reviewed it.
- The kernel's larger targets on Lean 4.35.0, `ZInQKernel.OneProof.Main` and `ZInQKernel.OneProof.Discharges`, were
  not built here. No file they import is changed.
- CI does not build this package. The recorded builds ran on one machine, outside a sandbox, with network access.
- `es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform` are neither proved nor used here. They stay
  hypotheses of `frozenTarget`, where the point of infinite order comes from them.

## Keeping it current

`kernel-src/` is made from the kernel's files as they are in the checkout, so the bridge follows main. When a kernel
file the bridge imports changes, run `./setup.sh` and build again, and run `statement_report.py` again: it fails if a
kernel declaration under one of the ten statements has come to lie on a line the patch changes. `sync_kernel.py`
stops if a hunk of `kernel-4.34.1.patch` no longer matches the kernel's text line for line, or if the patch names a
file the bridge no longer imports; port the change on Lean 4.34.1 and make the patch again with `git diff --no-index`
between the kernel's files and the adapted ones.

## Licences

The package fetches [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2)
at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` under the Apache License 2.0. Two files also incorporate
proofs from that revision.

- [`AnalyticRank.lean`](ZInQBridge/AnalyticRank.lean) copies `atlas_coeff` and `lSeries_eq` from
  [`lean/OAI/NumberTheory/BSD/WeakBSD.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean)
  and removes their `private` modifiers.
- [`RootNumber/PointCount.lean`](ZInQBridge/RootNumber/PointCount.lean) adapts the proof of `HW.eventually_lp` from
  [`lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Model.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Model.lean).
  The lemma `lp_eq_of_isUnit` states it at a single prime with the good-reduction and unit hypotheses explicit.

The six files under `ZInQBridge/TauCetiMW/` are from Tau Ceti, Apache License 2.0, copyright 2026 The Tau Ceti
contributors. Each keeps its header and names its source commit. `ZInQBridge/MathlibPort/QuadraticAlgebraInt.lean`
copies declarations of Mathlib v4.35.0 under the Apache License 2.0. Its header keeps the copyright lines of the
three Mathlib files and lists the changes.
[THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) lists all three.

`kernel-src/` is not committed. `setup.sh` writes it from files of this repository, which keep their own licences
and notices: the kernel's, Tau Ceti's inside it, the vendored Green–Tao proof (`ThirdParty/GreenTao/NOTICE.md`) and
the port from nasqret/z-in-q-lean (`ThirdParty/ZInQLeanQualitative/NOTICE.md`).
