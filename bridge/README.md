# The bridge to openai/math

This folder is a Lake package of its own. In Lean 4.34.1 it compiles the kernel's proof in one environment with
theorems that OpenAI proved in Lean and published in [openai/math](https://github.com/openai/math), and proves:

```lean
-- ℤ is a Diophantine subset of ℚ, with one hypothesis: the input of the manuscript's Lemma 5.4,
-- in the weakest form the kernel states, and as Cassels's Theorem 1.1 of 1962 (the kernel's `hCT`)
theorem ZInQ.Bridge.headline_of_casselsTateSquare
    (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.Headline
theorem ZInQ.Bridge.headline_of_casselsIV
    (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic) : ZInQ.Headline

-- the same from a weaker hypothesis, L(E_ℓ, 1) = 0 at the curves of Lemma 5.4, and from the statement
-- that the functional equation of L(E_ℓ, s) has sign −1
theorem ZInQ.Bridge.headline_of_vanishing (hV : ZInQ.Bridge.VanishingAtOneCurves) : ZInQ.Headline
theorem ZInQ.Bridge.headline_of_rootNumber (hW : ZInQ.Bridge.RootNumberNegOneCurves) : ZInQ.Headline

-- pole completeness, the manuscript's Theorem 5.2, from the same input
theorem ZInQ.Bridge.poleCompleteness_of_casselsTateSquare
    (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.PoleCompleteness

-- the kernel's hypothesis `hRC`, the manuscript's Theorem 5.3 (the restricted converse)
theorem ZInQ.Bridge.restrictedConverseGenuine :
    ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine

-- the six-contact height bound with a constant that exists but is not computed, in the kernel's two forms
theorem ZInQ.Bridge.logContactMin : ZInQ.LogContactMin
theorem ZInQ.Bridge.sixContactMinExists : ZInQ.SixContactMinExists
```

Theorem 5.3 comes from OpenAI's proofs that Tate–Shafarevich groups are finite and of the rank part of the conjecture of
Birch and Swinnerton-Dyer, and the height bound from OpenAI's proof of the abc conjecture. The first three theorems put
the height bound and the finiteness of Tate–Shafarevich groups into the kernel's own proof, which the bridge compiles
from the kernel's source text. The two theorems after them take the rational point they need from OpenAI's theorem
on the rank instead.

What the headline theorems assume. `ZInQ.OneProof.frozenTarget` has 25 open statements as hypotheses: 20 behind the
height estimate H, and `hRC`, `hCT`, `es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`, from which Lean
proves pole completeness. The headline theorems have one, `hCT`. The height bound from abc stands in for the 20. The
kernel uses `hRC` and the last three for one thing, a rational point of infinite order on curves whose 2^∞-Selmer
group has corank one, and the finiteness of the Tate–Shafarevich group gives that point without them. What is left,
Cassels's Theorem 1.1 of 1962, is printed with its proof; neither Mathlib nor openai/math has it in Lean.

`headline_of_vanishing` assumes less than `hCT`: that the L-function of E_ℓ vanishes at s = 1, for the curves
E_ℓ : y² = x(x − ℓ)(x + 3ℓ) at which Lemma 5.4 is applied. `hCT` implies that, and so does the statement that the
functional equation of L(E_ℓ, s) has sign −1, which is the hypothesis of `headline_of_rootNumber`. None of the three
is proved here. "What is left" below says what openai/math has for each.

What they conclude. `ZInQ.Headline` says that there are n and a polynomial P in n + 1 variables with integer
coefficients such that a rational number q is an integer exactly when P(q, w) = 0 for some n rational numbers w. It
is the statement frozen on 2026-12-13 ([docs/DECISIONS.md](../docs/DECISIONS.md)). It is not `ZInQ.FrozenTarget`,
which also fixes the number of variables and bounds the degree and the coefficients: the polynomial here depends on
the constant of the abc conjecture, which exists and which nothing here computes.

The kernel imports none of this. The kernel is on Lean 4.35.0; openai/math is on Lean 4.34.1, with its own Mathlib
revision and 59 dependency packages, and Lean does not load files compiled by another version. So `frozenTarget` still
takes its 25 hypotheses, [docs/one-proof/OPEN.md](../docs/one-proof/OPEN.md) is as it was, and no count changes. On
Lean 4.35.0 the kernel proves the step that needs none of OpenAI's theorems,
`ZInQ.headline_of_sixContactMinExists_poleCompleteness` (`ZInQKernel/MainQualitative.lean`): the headline from a height
bound with any constant and pole completeness. The bridge compiles the same source text on Lean 4.34.1 and supplies
the two.

## The headline

### What it uses

This and the next subsection are about the two theorems whose hypothesis is the input of Lemma 5.4,
`headline_of_casselsTateSquare` and `headline_of_casselsIV`. From openai/math at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:

- `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, the abc conjecture, through `ZInQ.Bridge.sixContactMinExists`
  (see "The height bound" below);
- `OAI.NumberTheory.ShaFiniteness.main`, the finiteness of Tate–Shafarevich groups, through `ZInQ.Bridge.finite_sha`
  (see "Theorem 5.3" below).

It does not use OpenAI's theorem on the rank, `OAI.NumberTheory.BSD.RADCOM.main`, and it does not use Theorem 5.3.
`ProofCheck.lean` walks the 248,639 constants that the proof of `headline_of_casselsTateSquare` depends on, through
types, definitions and proofs, and prints which of these theorems are among them.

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

### The proof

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

So `headline_of_casselsTateSquare` is a case of `headline_of_vanishing`; an `example` in the file checks that. The
two proofs take different things from openai/math. `headline_of_vanishing` uses the abc conjecture, OpenAI's theorem
on the rank (`RADCOM.independent` for the point, `RADCOM.main` for the existence of the L-function) and OpenAI's
modularity theorem (`OAI.NumberTheory.RankCircuits.LT.modularity`, through `lSeries_eq`, which identifies OpenAI's
L-function with Mathlib's L-series). It does not use the finiteness of Tate–Shafarevich groups: `ProofCheck.lean`
walks the 496,130 constants that its proof depends on, and `OAI.NumberTheory.ShaFiniteness.main`,
`ZInQ.Bridge.finite_sha` and `ZInQ.Bridge.restrictedConverseGenuine` are not among them.

### What is left

The weakest statement from which this package proves the headline is `VanishingAtOneCurves`: L(E_ℓ, 1) = 0 for the
positive squarefree ℓ ≡ 11 (mod 12) whose 2-Selmer system has 8 elements. Two statements give it, the input of
Lemma 5.4 and the sign of the functional equation, and neither is proved.

The input of Lemma 5.4. The kernel states it in three forms, each implying the next:

- `SelmerTwoPower.CasselsIVThm11Elliptic`, Cassels's Theorem 1.1 (*Arithmetic on curves of genus 1, IV*, 1962) for
  every elliptic curve E over ℚ: there is a bilinear form l on the Tate–Shafarevich group Ш(E/ℚ) with values in ℚ/ℤ
  such that l(ξ, ξ) = 0 for every ξ, and such that, for every positive integer m, η = mH for some H in Ш whenever
  l(ξ, η) = 0 for every ξ with mξ = 0. This is the type of `hCT` in `frozenTarget`.
- `PoleS12.CasselsTatePairingCurvesPS`: the pairing as Poonen and Stoll print it, alternating and non-degenerate
  modulo the divisible part, at the curves E_ℓ.
- `PoleS12.CasselsTateSquareCurves`: for every isomorphism of Ш(E_ℓ/ℚ)[2^∞] with (ℚ₂/ℤ₂)^t × F, F finite, the number
  of elements of F killed by 2 is a square.

`headline_of_casselsIV` takes the first and `headline_of_casselsTateSquare` the third. openai/math has no
Cassels–Tate pairing: no file under its `lean/OAI`, `lean/docs` or `lean/ComparatorChallenges` contains the word
"Cassels". Mathlib has none either. openai/math also has no statement that the order of a Tate–Shafarevich group is
a square, or that a rank or a Selmer corank is even or odd. What it proves about these groups is that they are
finite and, in a file this package does not compile, that the p-primary Selmer corank of an abelian variety over a
number field is its rank (`SAV.cor10`).

The sign of the functional equation. openai/math proves the functional equation itself: for every elliptic curve E
over ℚ there are L and Λ with `HW.IsCompletion E L Λ` (`OAI.NumberTheory.RankCircuits.LT.modularity.completion`), from
a weight-2 cusp form on Γ₀(N) that the Fricke involution maps to itself or to its negative
(`OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.StrongAt`). It says that the sign is 1 or −1 and not which, it fixes
the level N only up to its exponents at the primes of additive reduction, and none of its theorems computes the sign
of a curve or relates the signs of two curves. On paper the sign of E_ℓ is −1. E_ℓ is the twist of
y² = x(x + 1)(x − 3), a curve of conductor 48 and sign +1, by the quadratic character χ of ℚ(√−ℓ), whose conductor ℓ
is prime to 48, and such a twist multiplies the sign by χ(−48) = −1. A Lean proof along these lines needs three
things that are theorems of neither library: the functional equation of the twist of a cusp form by a quadratic
character, with its sign; that the Euler factors of E_ℓ are the twisted Euler factors at all but finitely many
primes; and the sign of one curve E_ℓ in each class of ℓ modulo 8, because Lean knows the level 48 only as 2^a · 3^b
and the twist then gives the sign up to χ(2)^a. The kernel lists the sign of a twist as a printed input, for prime
conductors (`AtkinLiTwistSign`, `ZInQKernel/Contrib/OneProof/RC/Even/AppEKatoRouteATwist.lean`). On this route the
point of infinite order needs no Selmer group, and every E_ℓ gets one.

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

The bridge restates neither the statements it proves nor the kernel's proofs. Its own statements are the three
propositions of `ZInQBridge/RootNumber.lean`, which are hypotheses of two of its theorems and are written with
Mathlib's definitions, OpenAI's and the kernel's `curve` and `SelM`. `sync_kernel.py` copies into
`kernel-src/` every module that the bridge imports from the kernel's checkout, 1,338 in all, and Lake compiles those
copies with Lean 4.34.1:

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
input of Lemma 5.4, and the two hypotheses that this package states itself. Under those two the kernel's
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

The two hypotheses of this package are not statements of the kernel, so for them the comparison says only how far
the Mathlib and Lean beneath them have moved. `VanishingAtOneCurves` adds no declaration: the 89 that differ under
it are among the 100 under Theorem 5.3. `RootNumberNegOneCurves` adds 18, under Mathlib's Γ-function and under ℤ_p:
the definitions of a measurable space and of the Borel σ-algebra, of the L^p seminorm, of `PadicInt`, and others. It
also rests on four definitions of openai/math (`HW.IsCompletion`, `HW.IsLFunction`, `HW.Euler`, `HW.localFactor`),
which the kernel's build does not have and the comparison leaves out, as it does the two declarations of this
package under each.

## Build it

It has been built on Linux only. It needs [elan](https://github.com/leanprover/elan), git, Python 3, about 60 GB of
disk and a machine with many cores: the bridge imports 16,068 modules of openai/math on top of Mathlib, and Lake
compiles every one of them. With 48 jobs on a 64-core server the five commands below took 35 minutes, 27 of them in
`lake build`, and left 51 GB in `bridge/`. That was measured for Theorem 5.3 alone, with 15,742 modules of
openai/math and 415 copied kernel modules. Since then: of the 326 modules of openai/math that the height bound adds,
312 were compiled separately in one minute, and 14 had been compiled before with other theorems of openai/math; and
with OpenAI's modules already built, the 1,338 copied modules and the 23 of the bridge compile in 11 minutes with 48
jobs and take 5.6 GB.

```
cd bridge
./setup.sh                                    # openai/math at the pinned commit, and kernel-src/
(cd openai-math/lean && lake update)          # OpenAI's own step: fetches its dependencies and applies its patches
(cd openai-math/lean && lake exe cache get)   # Mathlib's compiled files, if lake update did not fetch them
lake build                                    # OpenAI's modules that the bridge imports, then the bridge
lake env lean ProofCheck.lean                 # the types of the theorems, their axioms, and what the headline uses
```

`ProofCheck.lean` checks that the bridge's theorems have the types written at the top of this file, with the
kernel's statements as hypotheses and conclusions, and prints the axioms that they and their main steps depend on.
Each of its 18 lines of axioms should end with `[propext, Classical.choice, Quot.sound]`. Six more lines say what the
proof of `headline_of_casselsTateSquare` depends on: 248,639 constants, with OpenAI's abc theorem, OpenAI's
finiteness theorem and the kernel's `ZInQ.greenTaoDense` among them (`true`), and OpenAI's theorem on the rank and
the bridge's Theorem 5.3 not among them (`false`). Nine more say the same for `headline_of_vanishing`: 496,130
constants, with OpenAI's abc theorem, OpenAI's theorem on the rank in both forms used, OpenAI's modularity theorem
and `ZInQ.greenTaoDense` among them, and OpenAI's finiteness theorem, the bridge's `finite_sha` and the bridge's
Theorem 5.3 not among them.

Three things to know:

- `setup.sh` leaves an existing `openai-math` as it is and checks only its commit, so `openai-math` can be a link to a
  checkout of openai/math that is already built.
- openai/math's lakefile runs git while Lake reads it: it clones eleven of its dependencies and applies the patches in
  its `patches/` folder to them, and to sixteen more after `lake update`. It refuses dependencies that are not in
  `.lake/packages` under its own folder, which is why this package's `lakefile.toml` sets `packagesDir` to that folder.
- `lake-manifest.json` was written by `lake update` in `bridge/`. It pins the 59 dependencies at the commits of
  openai/math's own manifest. Do not run `lake update` here again unless `openai-math.rev` changes.

## What was checked, and what was not

Checked, on a 64-core Linux server of the maintainer's, on 2026-12-20.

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
  each of its 18 lines of axioms, and the dependency lines given above under "Build it".
- A file that is not in the package checked that the type of each of 15 theorems is the implication between the
  named statement constants, among them `headline_of_vanishing : VanishingAtOneCurves → ZInQ.Headline`,
  `headline_of_rootNumber : RootNumberNegOneCurves → ZInQ.Headline` and
  `vanishingAtOneCurves_of_casselsTateSquare : PoleS12.CasselsTateSquareCurves → VanishingAtOneCurves`.
- `StatementDeps.lean` and `statement_report.py`, with and without the comparison against the kernel's Mathlib and
  Lean sources, with the results given above. The kernel modules under the two new statements (`PoleManuscript` and
  `PoleRC/Defs`) are compiled from copies byte-identical to the repository's files.

Not checked:

- The kernel on Lean 4.35.0 never sees these proofs. Folding them into it needs either openai/math on the kernel's
  Lean version or the kernel on Lean 4.34.1.
- `hCT` is not proved. The headline theorems assume the Cassels–Tate input of Lemma 5.4, and nothing here formalizes
  the pairing.
- `VanishingAtOneCurves` and `RootNumberNegOneCurves` are not proved either. Nothing here computes the sign of a
  functional equation, and the only zero of an L-function at s = 1 that this package proves is the one that comes
  out of Lemma 5.4 and Theorem 5.3. That the sign of E_ℓ is −1, and that y² = x(x + 1)(x − 3) has conductor 48 and
  sign +1, is taken from the literature and from a numerical check of the functional equation for a few ℓ, not from
  Lean.
- `ZInQ.FrozenTarget` is not reached. `ZInQ.SixContactMin`, hypothesis H with its fixed constant, is not proved, and
  the polynomial of the headline theorems has no bound. openai/math also proves abc with an explicit constant,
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
- That the statements proved here and the statements the kernel compiles are the same terms. They are the same text,
  on two versions of Lean and Mathlib in which 103 of the declarations beneath them differ (see above).
- OpenAI's proofs were compiled here, and Lean's kernel accepted them; nobody on this project has read them. They are
  machine-written.
- No second checker ran on the bridge's theorems: no `lean4export`, no Comparator, no `con-leche`. OpenAI's own
  comparator challenge for abc (`ComparatorChallenges/ClassicalABC.lean`) was not run here either.
- The five commands were not run again from an empty folder after the height bound and the headline were added, so
  the 16,068 modules of openai/math have not been compiled in one run from `bridge/`: 15,742 of them were, and the
  rest in `openai-math/lean`. The later runs linked `openai-math` to that checkout.
- The four files of `ZInQKernel/Qualitative/` are a port of nasqret/z-in-q-lean's, made by an AI agent for this
  change. Lean checked the port; no person has reviewed it.
- The kernel's larger targets on Lean 4.35.0, `ZInQKernel.OneProof.Main` and `ZInQKernel.OneProof.Discharges`, were
  not built here. No file they import is changed.
- CI does not build this package. The builds ran on one machine, outside a sandbox, with network access.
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

openai/math is under the Apache License 2.0. It is fetched, not copied here, except for two lemmas in
`ZInQBridge/AnalyticRank.lean`, which says where they come from. The six files under `ZInQBridge/TauCetiMW/` are from
Tau Ceti, Apache License 2.0, copyright 2026 The Tau Ceti contributors; each keeps its header and names its source
commit. `ZInQBridge/MathlibPort/QuadraticAlgebraInt.lean` copies declarations of Mathlib v4.35.0, Apache License 2.0;
its header keeps the copyright lines of the three Mathlib files and lists the changes.
[THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) lists all three.

`kernel-src/` is not committed. `setup.sh` writes it from files of this repository, which keep their own licences
and notices: the kernel's, Tau Ceti's inside it, the vendored Green–Tao proof (`ThirdParty/GreenTao/NOTICE.md`) and
the port from nasqret/z-in-q-lean (`ThirdParty/ZInQLeanQualitative/NOTICE.md`).
