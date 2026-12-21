> This record describes the [qualitative checkout](https://github.com/Deicyde/diophantine-z-q/tree/2eb9c7df9ac8cf34ac4188eebccc1c00047146a9).

# Verification of ZInQ.Bridge.headline

**The solution passed on its own and in both comparisons.**
The [challenge](../Challenge.lean) contains only the proposition that ℤ is Diophantine in ℚ.
The [proof](../../../src/ZInQBridge/RootNumber/Sign.lean) imports neither the challenge nor any comparison code.

## Linux builds


The first Linux run began at 2026-12-21 03:41:53 UTC. The full `lake build` took 38 minutes 22 seconds
with 48 jobs. Project and openai/math build directories were empty at the start. The pinned toolchain,
Mathlib and third-party dependencies were available locally. Private mounts kept shared caches unchanged.

| Input | Revision |
| --- | --- |
| Project | [30e94efb0](https://github.com/Deicyde/diophantine-z-q/commit/30e94efb0f485dc9484c8a8b8135924f8416c9d1) |
| Lean | 4.34.1, `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | [d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |
| openai/math | [25d68c07](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) |
| lean4export | [076e8e57](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), built with Lean 4.34.1 |
| con-leche | Lean 4.37.0, [executable digests](tools.sha256) |

Lake completed 26,382 jobs. The build included 16,068 fresh openai/math modules, 1,369 fresh
project modules, the original checker target and 18 native build jobs.
The [compressed build log](dependency-build.log.gz) records that run. The solution is unchanged.
The new [statement](../Challenge.lean) removes the checker target from the source file.

The [second build](lake-build.log.gz) used an empty project build directory and the pinned openai/math
cache. It started at 2026-12-21 04:52:50 UTC, took 8 minutes 9 seconds,
and rebuilt all 1,369 project modules and the statement-only challenge. The build had 26,382 Lake jobs.
Both builds finished successfully. Neither build log contains `sorry`.
See the [run log](run.log), [input digests](../inputs.sha256), [script digests](scripts.sha256)
and [machine-readable results](summary.json).

## Proof and statement

[Extract.lean](../Extract.lean) checked the exact declaration type `ZInQ.Headline` and the expanded polynomial
statement. The [Lean output](extract.log) reports only `propext`, `Classical.choice` and `Quot.sound`.
The [graph audit](graph.txt) checked that every one of the 496,680 constants is reachable from the root
and verified all 22,274,950 distinct directed edges against the ID range. It confirmed the two rank
computations and the absence of both Cassels–Tate assumptions.

| Source | Loaded modules | Modules containing reachable constants | Reachable constants |
| --- | ---: | ---: | ---: |
| Project | 1,369 | 594 | 16,650 |
| openai/math | 16,068 | 14,698 | 325,509 |
| Mathlib | 8,530 | 3,946 | 144,959 |
| Lean and other libraries | 2,735 | 166 | 9,562 |
| Total | 28,702 | 19,404 | 496,680 |

The [graph checksums](graph.sha256) cover the uncompressed tables. All four matched a separate
extraction made using the earlier compiled proof. The graph counts individual Lean constants.
The checker counts serialized declaration records, which group inductive declarations, constructors
and recursors. The [module table](../closure/modules.tsv) makes the unused imports visible.

## Independent statement

[Challenge.lean](../Challenge.lean) declares one proposition with no axiom or placeholder.
With only Lean and the pinned third-party packages on the search path, the standalone
[statement check](standalone.log) passed. Its [foundational dependencies](statement.log) are the usual
three Lean axioms. For the [negative test](negative.log), the same comparison was given
`theorem ZInQ.Bridge.headline : True := True.intro`. The checker rejected its type.

## External checks of the proof

The [solution-only run](solution-only.log) accepted the complete proof export in verified mode.
It read one file. That file contains no goal placeholder. To repeat it after producing the exports, run

```sh
(cd .lake/recheck/exports && "$CON_LECHE" --verified --jobs=16 solution.ndjson)
```

[verify.sh](../verify.sh) also runs [con-leche --compare](https://github.com/leanprover/con-leche#--compare).
After Lake has finished building, the script creates a temporary module with two lines.

```lean
import Challenge
theorem ZInQ.Bridge.headline : ZInQ.Headline := sorry
```

This is the checker's request for a proof. The temporary module exists only during the comparison.
The checker labels its total “axioms justified” even for a theorem request. The last line of each
comparison log names `theorem ZInQ.Bridge.headline`. The script fails if the checker accepts zero
requests or omits that exact result. Neither comparison uses trusted mode or a trusted search path.

| Input | Solution records accepted | Goal records accepted | Theorems matched |
| --- | ---: | ---: | ---: |
| [Compiled closure](modules.log) | 483,181 | 2,845 | 1 |
| [Theorem-only exports](exports.log) | 483,180 | 2,845 | 1 |

The compiled comparison [starts its solution check from all records requested by the goal](https://github.com/leanprover/con-leche/blob/2605918cd2ebcb897eb357b29d3a3b7f8298a31e/ConLeche/Driver/Compare.lean#L170-L174).
It read one extra record relative to the independent solution export, which starts at the theorem alone.
The solution-only run and the export comparison each checked the same 483,180 solution records.

The [exports](exports.sha256) matched the solution from the first build and the
[goal compiled separately](independent-challenge.sha256) with the project and openai/math excluded.
The raw solution export occupies 9,822,740,761 bytes. The project includes
the checksums and instructions to reproduce both exports. The bounded theorem `ZInQ.FrozenTarget`
is outside this challenge.

## Scope of the check

As an extra test, the first run asked con-leche to check every declaration in every imported module.
It [stopped](all-imports.log) at `_private.ZInQ.ExplicitCutoffBounds.0.ZInQ.ExplicitCutoffBounds.d_def`.
The definition contains a power of 3 with exponent 256 · (324!)⁴, beyond the checker's
[32-bit exponent limit](https://github.com/leanprover/con-leche/blob/master/OVERVIEW.md).
The build itself passed. The [module table](../closure/modules.tsv) records zero reachable declarations
in `ZInQ.ExplicitCutoffBounds`. The default [verification script](../verify.sh) checks the complete
dependency closure of `ZInQ.Bridge.headline` in verified mode.
