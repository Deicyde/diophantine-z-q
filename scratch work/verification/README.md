# Verification of ZInQ.Bridge.headline

## Dependency build

The original Linux run began at 2026-12-21 03:41:53 UTC. The full `lake build` took 38 minutes 22 seconds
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
The new [statement](../../comparator/Challenge.lean) removes the checker target from the source file.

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
and recursors. The [module table](../../source/closure/modules.tsv) makes the unused imports visible.

## Independent statement

[Challenge.lean](../../comparator/Challenge.lean) declares one proposition with no axiom or placeholder.
With only Lean and the pinned third-party packages on the search path, the standalone
[statement check](standalone.log) passed. Its [foundational dependencies](statement.log) are the usual
three Lean axioms. For the [negative test](negative.log), the same comparison was given
`theorem ZInQ.Bridge.headline : True := True.intro`. The checker rejected its type.

## Scope of the check

As an extra test, the first run asked con-leche to check every declaration in every imported module.
It [stopped](all-imports.log) at `_private.ZInQ.ExplicitCutoffBounds.0.ZInQ.ExplicitCutoffBounds.d_def`.
The definition contains a power of 3 with exponent 256 · (324!)⁴, beyond the checker's
[32-bit exponent limit](https://github.com/leanprover/con-leche/blob/master/OVERVIEW.md).
The build itself passed. The [module table](../../source/closure/modules.tsv) records zero reachable declarations
in `ZInQ.ExplicitCutoffBounds`. The default [verification script](../../verify.sh) checks the complete
dependency closure of `ZInQ.Bridge.headline` in verified mode.
