# Sources, licences and modifications

The [fork’s notice](NOTICE) and [Apache 2.0 licence](LICENSE) apply to the fork’s original work.
Existing work from the parent repository and all third-party material retain their respective terms.
The original [source inventory](https://github.com/Deicyde/diophantine-z-q/blob/abbf6066d340594257f5ceca0844a57f58a83610/THIRD_PARTY_NOTICES.md) also covers material outside this submission.
See the [contributor record](CONTRIBUTORS.md) for the mathematical sources and the [dependency index](licences/DEPENDENCIES.tsv)
for the pinned library projects. The original source headers are preserved.

The paths below are relative to the assembled `src/` directory. The proof files come from the
[fork at abbf606](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610/src). Its
[compatibility changes](https://github.com/Deicyde/diophantine-z-q/blob/abbf6066d340594257f5ceca0844a57f58a83610/scratch%20work/check_source.py) adapt the original project to Lean 4.34.1.

## Code in the project

* **Size estimates.** The four modules [ConstantsBound](proof/ConstantsBound.lean),
  [HeightBound](proof/HeightBound.lean), [TemplateBound](proof/TemplateBound.lean) and
  [SizeAssembly](proof/SizeAssembly.lean) are new in the fork. Their headers name what they adapt:
  HeightBound adapts `HeightFromABC.lean`, `ABCAlgebra.lean`, `ABCHeight.lean` and `LogHeight.lean`
  from `ZInQKernel/Contrib/OneProof/BhargavaBurungale`; TemplateBound adapts the argument of
  `ZInQ.Size.admissible_cutoff` in `ZInQKernel/Size/Majorants/Cutoff.lean`; SizeAssembly extends the
  variable count of `ZInQKernel/Qualitative/{FinitePolynomial,Headline}.lean`, which port
  nasqret/z-in-q-lean (below, Apache 2.0). ConstantsBound and HeightBound
  use the statement and proof of effective abc from
  [openai/math at 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective),
  which the build imports and does not copy.
* **Qualitative assembly.** The four files under [ZInQKernel/Qualitative](proof/ZInQKernel/Qualitative/)
  adapt the construction of [nasqret/z-in-q-lean](https://github.com/nasqret/z-in-q-lean/tree/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded).
  The [notice](licences/ZInQLeanQualitative/NOTICE.md) describes the theorem, module and namespace changes
  and the [licence](licences/ZInQLeanQualitative/LICENSE) is Apache 2.0.
* **Green–Tao.** `Submission` and `ChallengeDeps` come from this repository’s
  [Green–Tao tree](../ThirdParty/GreenTao/). Vasily Ilin directed the original work with GPT-5.6 Sol in Codex.
  See the [port notice](licences/GreenTao/NOTICE.md) and [Apache 2.0 licence](licences/GreenTao/LICENSE).
* **Tau Ceti.** Copyright 2026 The Tau Ceti contributors. The build imports 530 modules under
  `ZInQKernel/Contrib/TauCeti` from the port described in the [notice](licences/TauCeti/NOTICE).
  Six further modules under `ZInQBridge/TauCetiMW` come from
  [3bed7e3](https://github.com/TauCetiProject/TauCeti/tree/3bed7e37f3c504a99e8c07e9f309540812a7aa90).
  The port redirects imports, preserves namespaces and adjusts the proof of `valuation_algebraMap_eq`
  in `BadPrimes.lean`. The [Apache 2.0 licence](licences/TauCeti/LICENSE) covers both groups.
* **Hilbert’s tenth problem over ℤ.** Copyright 2026 Cameron Freer. The 55 modules under
  [ZInQKernel/Contrib/Hilbert10](proof/ZInQKernel/Contrib/Hilbert10/) port the proof of the theorem of Davis,
  Putnam, Robinson and Matiyasevich from
  [cameronfreer/hilbert10 at 53313aa](https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf):
  `Hilbert10/Endpoints.lean` and the modules it imports, with imports redirected and namespaces preserved, and
  one file restored from [c979f02](https://github.com/cameronfreer/hilbert10/tree/c979f0267fc892730f87814d87a8c851aadd72eb)
  because the pinned Mathlib lacks two lemmas. The [notice](licences/Hilbert10/NOTICE.md) lists the files and
  the changes, and the [licence](licences/Hilbert10/LICENSE) is Apache 2.0.
  [Corollaries/Hilbert10Z.lean](proof/Corollaries/Hilbert10Z.lean), which relates that project’s encoding of
  polynomials to the one of `comparator/Hilbert10Q.lean`, is original to the fork. These files were added
  after the fork’s snapshot at abbf606.
* **Selberg sieve.** Copyright 2023 Arend Mellendijk. The four modules under `ZInQKernel/Sieve` use
  [PrimeNumberTheoremAnd at 127b50e](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea)
  with imports redirected. In `ZInQKernel/Density/GaussSieve/SelbergSum.lean`, the adaptation
  `prod_factors_sum_pow_mult` of `Sieve.prod_factors_sum_pow_compMult` uses multiplicativity
  in place of complete multiplicativity. See the [Apache 2.0 licence](licences/Sieve/LICENSE) and
  [original attribution](https://github.com/Deicyde/diophantine-z-q/blob/abbf6066d340594257f5ceca0844a57f58a83610/THIRD_PARTY_NOTICES.md#notice-vendored-selberg-sieve-primenumbertheoremand).

## Adaptations of library proofs

* **OpenAI math.** Copyright 2026 The Formal Conjectures Authors, Apache 2.0.
  [AnalyticRank.lean](proof/ZInQBridge/AnalyticRank.lean) makes `atlas_coeff` and `lSeries_eq` from
  [WeakBSD.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean) available outside their original file.
  [PointCount.lean](proof/ZInQBridge/RootNumber/PointCount.lean) adapts `HW.eventually_lp` from
  [Model.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Model.lean)
  to a single prime with explicit good-reduction and unit hypotheses.
* **Mathlib.** Copyright 2025 Antoine Chambert-Loir and 2026 Xavier Roblot, Apache 2.0.
  [QuadraticAlgebraInt.lean](proof/ZInQBridge/MathlibPort/QuadraticAlgebraInt.lean) ports declarations from
  [Mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/tree/v4.35.0/Mathlib/Algebra/QuadraticAlgebra)
  into one file for the pinned Mathlib revision. Its header lists the sections used, the omitted
  `QuadraticAlgebra.Int.isDomain_iff` and the different proof of the domain instance.
