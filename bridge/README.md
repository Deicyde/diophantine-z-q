# The bridge to openai/math

This folder is a Lake package of its own. In Lean 4.34.1 it proves the kernel's hypothesis `hRC`, the manuscript's
Theorem 5.3 (the restricted converse), from two theorems that OpenAI proved in Lean and published in
[openai/math](https://github.com/openai/math):

```lean
theorem ZInQ.Bridge.restrictedConverseGenuine :
    ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine
```

The kernel does not import it. The kernel is on Lean 4.35.0; openai/math is on Lean 4.34.1, with its own Mathlib
revision and 59 dependency packages, and Lean does not load files compiled by another version. So
`ZInQ.OneProof.frozenTarget` still takes `hRC` as a hypothesis, `hRC` is still a row of
[docs/one-proof/OPEN.md](../docs/one-proof/OPEN.md), and no count changes. What the bridge shows is that the statement
of `hRC`, compiled from the kernel's own source text, follows from OpenAI's two theorems.

## What it uses

From openai/math at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (its scope document is
[lean/docs/386.md](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md)):

- `OAI.NumberTheory.ShaFiniteness.main`: the Tate–Shafarevich group of every elliptic curve over ℚ is finite;
- `OAI.NumberTheory.BSD.RADCOM.main`: for every elliptic curve E over ℚ, exactly one entire function L agrees with the
  Euler product of E for Re s > 3/2, and the order of vanishing of L at s = 1 is the rank of E(ℚ).

From Tau Ceti: the Mordell–Weil theorem over number fields (`WeierstrassCurve.Affine.fg_point_of_numberField`). The
kernel's copy of Tau Ceti does not have it yet, so its six files are copied into `ZInQBridge/TauCetiMW/` from the Tau
Ceti commit that openai/math pins (`3bed7e37f3c504a99e8c07e9f309540812a7aa90`), with their imports pointed at the
kernel's copy.

## The proof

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

## How the statement is shared with the kernel

The bridge does not restate Theorem 5.3. `sync_kernel.py` copies into `kernel-src/` the kernel modules that the bridge
imports: `ZInQKernel/Contrib/OneProof/SelmerTwoPower.lean`, the two `ZInQKernel/Hypotheses/Pole*.lean` files and the
412 Tau Ceti modules under them, 415 in all. Lake compiles those copies with Lean 4.34.1.

36 of the 415 do not compile on the older Mathlib as they stand, and `kernel-4.34.1.patch` adapts them. Its 46 hunks
change proofs (two of them proofs of propositions inside the definitions `MulEquiv.resFunctorEquiv` and
`comapMk'OpenNormalOrderIso`), names of Mathlib lemmas and imports, and four other things:
the body of the definition `quotientAlgEquivResidueFieldOfPrime` (the same equivalence, packaged differently), an
instance argument of three theorems of `RingTheory/Valuation/Discrete/Order.lean`, one added instance in
`FieldTheory/FunctionField/Place/Basic.lean` (these three in the theory of valuations and places of function fields), and `Preorder`
strengthened to `PartialOrder` in two lemmas of `Order/CompactlyGenerated.lean`.

None of this reaches the statement. A Lean program walked the dependencies of
`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine` in the compiled environment, through the type of every
constant and the body of every definition: 7,696 constants. Those that come from the kernel lie in 13 modules, and one
of the 13 is patched, `…/ContCohomology/ExplicitFunctoriality.lean`: the patch changes line 1002 of it, inside a proof,
and the four definitions the statement uses are declared at lines 68–76, 239–244, 357–362 and 738–743. So every
declaration the statement depends on is compiled from text the patch leaves alone. Under that text sit Mathlib's
definitions, and those are the ones of the older Mathlib (`d13f23b7`, where the kernel has `56a00585`).

## Build it

It needs Linux, [elan](https://github.com/leanprover/elan), git, Python 3, about 60 GB of disk, and a machine with many
cores: OpenAI's proofs of the two theorems are about 12,000 Lean modules on top of Mathlib.

```
cd bridge
./setup.sh                                    # openai/math at the pinned commit, and kernel-src/
(cd openai-math/lean && lake update)          # OpenAI's own step: fetches its dependencies and applies its patches
(cd openai-math/lean && lake exe cache get)   # Mathlib's compiled files
lake build                                    # OpenAI's modules that the bridge imports, then the bridge
lake env lean ProofCheck.lean                 # the type of the theorem, and its axioms
```

`ProofCheck.lean` checks that the theorem has the type of the kernel's `hRC` and prints the axioms that it and its four
steps depend on. Each line should end with `[propext, Classical.choice, Quot.sound]`.

Three things to know:

- `setup.sh` leaves an existing `openai-math` as it is and checks only its commit, so `openai-math` can be a link to a
  checkout of openai/math that is already built.
- openai/math's lakefile runs git while Lake reads it: it clones eleven of its dependencies and applies the patches in
  its `patches/` folder to them, and to sixteen more after `lake update`. It refuses dependencies that are not in
  `.lake/packages` under its own folder, which is why this package's `lakefile.toml` sets `packagesDir` to that folder.
- `lake-manifest.json` was written by `lake update` in `bridge/`. It pins the 59 dependencies at the commits of
  openai/math's own manifest. Do not run `lake update` here again unless `openai-math.rev` changes.

## What was checked, and what was not

Checked, on a 64-core Linux server of the maintainer's, on 2026-12-20, with the kernel sources of main at `498e451f0`:

- `lake build` in `bridge/` finished with exit code 0 and no error: Lake compiled the 415 kernel modules and the 18
  modules of the bridge, and found OpenAI's modules, built earlier in the same checkout by `lake build` in
  `openai-math/lean`, up to date (25,118 jobs in all).
- `lake env lean ProofCheck.lean` printed `[propext, Classical.choice, Quot.sound]` for the theorem and for each of
  its four steps. No `sorry`, and no axiom beyond Lean's three standard ones.
- The dependency walk described above.
- `setup.sh` on an empty folder produced a checkout of openai/math with the same files as the one that was built.

Not checked:

- The kernel on Lean 4.35.0 never sees this proof. Folding it into `frozenTarget` needs either openai/math on the
  kernel's Lean version or the kernel on Lean 4.34.1.
- OpenAI's proofs were compiled here, and Lean's kernel accepted them; nobody on this project has read them. They are
  machine-written.
- No second checker ran on the bridge's theorem: no `lean4export`, no Comparator, no `con-leche`.
- CI does not build this package. The build ran on one machine, outside a sandbox, with network access.
- The other four hypotheses of pole completeness (`hCT`, `es24`, `gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`)
  are untouched. OpenAI's two theorems may make some of them unnecessary; that has not been looked at.

## Keeping it current

`kernel-src/` is made from the kernel's files as they are in the checkout, so the bridge follows main. When a kernel
file the bridge imports changes, run `./setup.sh` and build again. `sync_kernel.py` stops if a hunk of
`kernel-4.34.1.patch` no longer matches the kernel's text line for line, or if the patch names a file the bridge no
longer imports; port the change on Lean 4.34.1 and make the patch again with `git diff --no-index` between the kernel's
files and the adapted ones.

## Licences

openai/math is under the Apache License 2.0. It is fetched, not copied here, except for two lemmas in
`ZInQBridge/AnalyticRank.lean`, which says where they come from. The six files under `ZInQBridge/TauCetiMW/` are from
Tau Ceti, Apache License 2.0, copyright 2026 The Tau Ceti contributors; each keeps its header and names its source
commit. [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) lists both.
