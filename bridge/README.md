# The bridge to openai/math

This folder is a Lake package of its own. In Lean 4.34.1 it proves two statements of the kernel from theorems that
OpenAI proved in Lean and published in [openai/math](https://github.com/openai/math):

```lean
-- the kernel's hypothesis `hRC`, the manuscript's Theorem 5.3 (the restricted converse)
theorem ZInQ.Bridge.restrictedConverseGenuine :
    ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine

-- the six-contact height bound with a constant that exists but is not computed, in the kernel's two forms
theorem ZInQ.Bridge.logContactMin : ZInQ.LogContactMin
theorem ZInQ.Bridge.sixContactMinExists : ZInQ.SixContactMinExists
```

The first comes from OpenAI's proofs that Tate–Shafarevich groups are finite and of the rank part of the conjecture of
Birch and Swinnerton-Dyer, the second from OpenAI's proof of the abc conjecture.

The kernel imports neither. The kernel is on Lean 4.35.0; openai/math is on Lean 4.34.1, with its own Mathlib
revision and 59 dependency packages, and Lean does not load files compiled by another version. So
`ZInQ.OneProof.frozenTarget` still takes `hRC` as a hypothesis, `hRC` is still a row of
[docs/one-proof/OPEN.md](../docs/one-proof/OPEN.md), and no count changes. What the bridge shows is that these
statements, compiled from the kernel's own source text on openai/math's Lean and Mathlib, follow from OpenAI's
theorems.

The height bound proved here is not the kernel's hypothesis H either. H is `ZInQ.SixContactMin`, the bound
h(u) ≤ H₆(D) · M(u)²⁴ with the fixed constant H₆(D), and abc gives a constant that exists and that nothing here bounds.
`LogContactMin` and `SixContactMinExists` (`ZInQKernel/Hypotheses/HeightExists.lean`) are the bounds with the constant
quantified. The route chosen on 2026-12-13 ([docs/DECISIONS.md](../docs/DECISIONS.md)) is to reach `ZInQ.Headline`
with such a bound in place of H; no theorem of the kernel takes either statement yet, and the 20 open statements of H
are as they were.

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

## How the statements are shared with the kernel

The bridge does not restate what it proves. `sync_kernel.py` copies into `kernel-src/` the kernel modules that the
bridge imports, 444 in all, and Lake compiles those copies with Lean 4.34.1:

- for Theorem 5.3, `ZInQKernel/Contrib/OneProof/SelmerTwoPower.lean`, the two `ZInQKernel/Hypotheses/Pole*.lean` files
  and the 412 Tau Ceti modules under them (415);
- for the height bound, the ten files of the derivation from classical abc, `ZInQKernel/Hypotheses/HeightExists.lean`
  and the 16 kernel modules under them, which define the height, the contact set and the constants of `Mult.S_mul`
  (27);
- two modules of the upstream helper snapshot `lean/ZInQ/`, `ExplicitCutoffBounds.lean` and
  `NumericalTowerBounds.lean`, which `ZInQKernel/Syntax/Constants/Fixed.lean` imports.

37 of the 444 do not compile on the older Mathlib as they stand, and `kernel-4.34.1.patch` adapts them. Its 47 hunks
change proofs (two of them proofs of propositions inside the definitions `MulEquiv.resFunctorEquiv` and
`comapMk'OpenNormalOrderIso`), names of Mathlib lemmas and imports, and five other things: the body of the definition
`quotientAlgEquivResidueFieldOfPrime` (the same equivalence, packaged differently), an instance argument of three
theorems of `RingTheory/Valuation/Discrete/Order.lean`, one added instance in
`FieldTheory/FunctionField/Place/Basic.lean` (these three in the theory of valuations and places of function fields),
`Preorder` strengthened to `PartialOrder` in two lemmas of `Order/CompactlyGenerated.lean`, and the last section of
`ZInQKernel/Model/Field/Basic.lean`, on the order ℤ[√2], which is removed: it needs Mathlib's
`Algebra/QuadraticAlgebra/Int.lean`, which the older Mathlib does not have, and no other copied module uses it.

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

A few constants in each row (6, 4, 4 and 1) are compiler-made helpers without a source position of their own; none of
them is the kernel's. Of the 13 kernel modules under Theorem 5.3 one is adapted,
`…/ContCohomology/ExplicitFunctoriality.lean`: the patch changes its line 1002, inside a proof, and the four
definitions the statement uses are declared at lines 68–76, 239–244, 357–362 and 738–743. None of the kernel modules
under the other three statements is adapted. So every kernel declaration that a statement depends on is compiled from
text the patch leaves alone. `statement_report.py` fails if that stops being true.

The other declarations are Mathlib's and Lean's own, and there the two builds differ: the bridge has Lean 4.34.1 and
Mathlib `d13f23b7`, the kernel Lean 4.35.0 and Mathlib `56a00585`. Given the source trees of the kernel's versions,
`statement_report.py --mathlib … --lean-src …` compares the text of each declaration:

| Statement | Mathlib: same text (of these, in another file) | Mathlib: differ | Lean: same text | Lean: differ | Batteries: not compared |
| --- | --- | --- | --- | --- | --- |
| `RestrictedConverseGenuine` | 3,937 (60) | 79 | 702 | 21 | 9 |
| `LogContactMin`, `SixContactMinExists` | 1,322 (38) | 16 | 700 | 20 | 7 |
| `BhargavaBurungale.ClassicalABC` | 907 (28) | 10 | 494 | 18 | 6 |

103 declarations differ in all, and `--list FILE` writes them to a file. Under Theorem 5.3 the 100 range from an added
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
`instAddCommGroupWithOne` differs. So each statement is the same text in both builds, but the two builds do not unfold
it to the same term.

## Build it

It has been built on Linux only. It needs [elan](https://github.com/leanprover/elan), git, Python 3, about 55 GB of
disk and a machine with many cores: the bridge imports 16,068 modules of openai/math on top of Mathlib, and Lake
compiles every one of them. With 48 jobs on a 64-core server the five commands below took 35 minutes, 27 of them in
`lake build`, and left 51 GB in `bridge/`. That was measured before the height bound was added, with 15,742 modules of
openai/math. Of the 326 that the height bound adds, 312 were compiled separately in one minute, and 14 had been
compiled before with other theorems of openai/math.

```
cd bridge
./setup.sh                                    # openai/math at the pinned commit, and kernel-src/
(cd openai-math/lean && lake update)          # OpenAI's own step: fetches its dependencies and applies its patches
(cd openai-math/lean && lake exe cache get)   # Mathlib's compiled files, if lake update did not fetch them
lake build                                    # OpenAI's modules that the bridge imports, then the bridge
lake env lean ProofCheck.lean                 # the type of the theorem, and its axioms
```

`ProofCheck.lean` checks that the bridge's theorems have the types of the kernel's statements (`hRC`,
`LogContactMin`, `SixContactMinExists` and `ClassicalABC`) and prints the axioms that they and the four steps of
Theorem 5.3 depend on. Each of its eight lines should end with `[propext, Classical.choice, Quot.sound]`.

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

Not checked:

- The kernel on Lean 4.35.0 never sees these proofs. Folding them into it needs either openai/math on the kernel's
  Lean version or the kernel on Lean 4.34.1.
- `ZInQ.SixContactMin`, hypothesis H with its fixed constant, is not proved, and no theorem of the kernel derives
  `ZInQ.Headline` from `SixContactMinExists` yet. openai/math also proves abc with an explicit constant,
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
- The five commands were not run again from an empty folder after the height bound was added, so the 16,068 modules
  of openai/math have not been compiled in one run from `bridge/`: 15,742 of them were, and the rest in
  `openai-math/lean`.
- CI does not build this package. The builds ran on one machine, outside a sandbox, with network access.
- The other four hypotheses of pole completeness (`hCT`, `es24`, `gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`)
  are untouched. OpenAI's theorems may make some of them unnecessary; that has not been looked at.

## Keeping it current

`kernel-src/` is made from the kernel's files as they are in the checkout, so the bridge follows main. When a kernel
file the bridge imports changes, run `./setup.sh` and build again, and run `statement_report.py` again: it fails if a
kernel declaration under one of the four statements has come to lie on a line the patch changes. `sync_kernel.py`
stops if a hunk of `kernel-4.34.1.patch` no longer matches the kernel's text line for line, or if the patch names a
file the bridge no longer imports; port the change on Lean 4.34.1 and make the patch again with `git diff --no-index`
between the kernel's files and the adapted ones.

## Licences

openai/math is under the Apache License 2.0. It is fetched, not copied here, except for two lemmas in
`ZInQBridge/AnalyticRank.lean`, which says where they come from. The six files under `ZInQBridge/TauCetiMW/` are from
Tau Ceti, Apache License 2.0, copyright 2026 The Tau Ceti contributors; each keeps its header and names its source
commit. [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) lists both.
